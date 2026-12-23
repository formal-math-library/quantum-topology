/-
Potentials in the faces of parts with the shape of plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CollapseTurn

/-!
# Potentials in the parts

The faces of a part are simply connected, so they have potentials of the values in the faces. With
these the values at the corners go over to the complex with plates, and along a line of marks one
slides by the differences of the potentials.

## Main definitions

* `PatternedComplex.CollapseSetting.potential`: the potential of a region.
* `PatternedComplex.CollapseSetting.backCochain`: the values of the faces of the plates.

## Main results

* `PatternedComplex.CollapseSetting.crossing_backCochain`.
* `PatternedComplex.CollapseSetting.slide_emb`: along a line one slides to its first segment.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting

open Equiv PlateData

variable {C : PatternedComplex} {D : C.PlateData} (S : C.CollapseSetting D) {k : Fin S.count}

/-- The faces of a part have potentials of the values in the faces. -/
theorem exists_partPotential (k : Fin S.count) : ∃ φ : Fin (S.part k).size → C.FacePi,
    (∀ x, (S.part k).IsOffChain (S.out k) x → φ ((S.part k).next x) = φ x) ∧
      ∀ x, (S.part k).IsOffChain (S.out k) x → (S.part k).mark x = false →
        φ x * (S.part k).crossing (fun y => C.faceCorner (S.emb k y)) x *
          (φ ((S.part k).boundaryMate x))⁻¹ = 1 := by
  refine (S.shape k).potential _ _ fun x hx hu => ?_
  have hx' := ((S.shape k).face_mate x hx hu).1
  have hm : C.boundaryMate (S.emb k x) = S.emb k ((S.part k).boundaryMate x) :=
    S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hx'.2
  have h := C.faceCochain.crossing_mate (S.emb k x)
    (by rw [S.kind_emb_of_isOffChain hx]; exact nofun) ((S.mark_emb k x hx hx').symm.trans hu)
  rw [hm, crossing, crossing, S.turn_emb hx hx',
    S.turn_emb hx' (by rwa [boundaryMate_boundaryMate])] at h
  exact h

/-- The potential of a region of a part. -/
noncomputable def partPotential (k : Fin S.count) : Fin (S.part k).size → C.FacePi :=
  (S.exists_partPotential k).choose

/-- **The potential of a region**: one outside the parts. -/
noncomputable def potential : Fin C.size → C.FacePi :=
  S.byPart (fun _ => 1) S.partPotential

/-- The value at a corner seen from the potential of its region. -/
noncomputable def cornerValue (d : Fin C.size) : C.FacePi :=
  S.potential d * C.faceCorner d

/-- A region of a part has one potential. -/
theorem partPotential_next {x : Fin (S.part k).size}
    (hx : (S.part k).IsOffChain (S.out k) x) :
    S.partPotential k ((S.part k).next x) = S.partPotential k x :=
  (S.exists_partPotential k).choose_spec.1 x hx

/-- A region of lakes, or one outside the parts, has one potential. -/
theorem potential_next {d : Fin C.size} (h : d ∈ D.kept ∨ C.kind d = .lake) :
    S.potential (C.next d) = S.potential d := by
  by_cases hd : d ∈ D.kept
  · rw [potential, S.byPart_of_mem _ _ hd, S.byPart_of_mem _ _ (D.next_mem hd)]
  obtain ⟨k, x, rfl⟩ := S.exists_emb hd
  have hk := h.resolve_left hd
  have hq : x ∉ (S.part k).quadDarts (S.out k) := fun hq => by
    rw [(S.chain_dart k hq).1] at hk
    exact RegionKind.noConfusion hk
  rw [potential, ← S.emb_next, byPart_emb, byPart_emb,
    S.partPotential_next ⟨(S.kind_emb k x hq).trans hk, hq⟩]

/-- A region at a visible dart has one potential. -/
theorem potential_turn_of_isVisible {d : Fin C.size} (h : S.IsVisible d) :
    S.potential (C.turn d) = S.potential (C.boundaryMate d) := by
  obtain ⟨⟨-, hd | ⟨k, x, hx, e⟩⟩, -⟩ := S.boundaryMate_outside h
  · exact S.potential_next (.inl hd)
  · exact S.potential_next (.inr (e ▸ S.kind_emb_of_isOffChain hx.1))

/-- The value at a corner is kept by a turn at an inner edge without mark. -/
theorem cornerValue_turn {d : Fin C.size} (h : S.IsInner d) (hu : C.mark d = false) :
    S.cornerValue (C.turn d) = S.cornerValue d := by
  obtain ⟨k, x, hx, hm, rfl⟩ := h
  have he := (S.exists_partPotential k).choose_spec.2 x hx ((S.mark_emb k x hx hm).trans hu)
  rw [crossing] at he
  rw [cornerValue, cornerValue, potential, S.turn_emb hx hm, byPart_emb, byPart_emb, turn_apply,
    S.partPotential_next hm]
  refine (eq_of_mul_inv_eq_one ?_).symm
  refine Eq.trans ?_ he
  simp only [partPotential, turn_apply]
  group

/-- The value at a corner is kept along turns at inner edges without marks. -/
theorem cornerValue_pow {d : Fin C.size} {n : ℕ} (hn : 0 < n)
    (h : ∀ i, 0 < i → i < n → S.IsInner ((C.turn ^ i) d) ∧ C.mark ((C.turn ^ i) d) = false) :
    S.cornerValue ((C.turn ^ n) d) = S.cornerValue (C.turn d) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
    · obtain ⟨hi, hu⟩ := h n hpos (Nat.lt_succ_self n)
      rw [pow_succ', Perm.mul_apply, S.cornerValue_turn hi hu,
        ih hpos fun i h₁ h₂ => h i h₁ (by omega)]

/-- One turn with plates keeps the values over it. -/
theorem cornerValue_liftDart_turn {e : Fin (C.plated D).size}
    (he : (C.plated D).kind e ≠ .glued) :
    S.cornerValue (S.liftDart ((C.plated D).turn e)) =
      S.cornerValue (C.turn (S.liftDart e)) := by
  obtain ⟨n, hn, e', h⟩ := S.turn_liftDart he
  rw [← e', S.cornerValue_pow hn h]

/-- The crossing at a dart over a dart of the boundary, in the values of corners. -/
theorem cornerValue_crossing {d : Fin C.size} (h : S.IsVisible d) :
    S.cornerValue d * (S.cornerValue (S.liftDart ((C.plated D).turn (S.outside d))))⁻¹ =
      S.potential d * C.crossing C.faceCorner d * (S.potential (C.boundaryMate d))⁻¹ := by
  rw [S.cornerValue_liftDart_turn (S.kind_outside_ne h), S.liftDart_outside h, cornerValue,
    cornerValue, S.potential_turn_of_isVisible h, crossing]
  group

open scoped Classical in
/-- **The values of the faces with plates**, from those over them. -/
noncomputable def backCochain : (C.plated D).FaceCochain C.FacePi where
  corner e := if (C.plated D).kind e = .glued then 1 else S.cornerValue (S.liftDart e)
  crossing_mate e he hu := by
    obtain ⟨hv, ho⟩ := S.isVisible_liftDart he hu
    obtain ⟨hv', ho'⟩ := S.boundaryMate_outside hv
    rw [ho] at ho'
    have he' := kind_boundaryMate_ne he
    have h := C.faceCochain.crossing_mate _ hv.1 ((S.mark_outside hv).symm.trans (ho.symm ▸ hu))
    simp only [crossing, if_neg he, if_neg he', if_neg ((kind_turn_ne_iff _).2 he),
      if_neg ((kind_turn_ne_iff _).2 he')]
    have c₁ := S.cornerValue_crossing hv
    have c₂ := S.cornerValue_crossing hv'
    rw [ho] at c₁
    rw [← ho', boundaryMate_boundaryMate] at c₂
    rw [ho'] at c₂ ⊢
    rw [S.liftDart_outside hv', c₂, c₁]
    calc S.potential (C.boundaryMate (S.liftDart e)) *
          C.crossing C.faceCorner (C.boundaryMate (S.liftDart e)) *
          (S.potential (S.liftDart e))⁻¹ * (S.potential (S.liftDart e) *
          C.crossing C.faceCorner (S.liftDart e) *
          (S.potential (C.boundaryMate (S.liftDart e)))⁻¹)
        = S.potential (C.boundaryMate (S.liftDart e)) *
          (C.crossing C.faceCorner (C.boundaryMate (S.liftDart e)) *
            C.crossing C.faceCorner (S.liftDart e)) *
          (S.potential (C.boundaryMate (S.liftDart e)))⁻¹ := by group
      _ = 1 := by
        rw [show C.crossing C.faceCorner (C.boundaryMate (S.liftDart e)) *
          C.crossing C.faceCorner (S.liftDart e) = 1 from h]
        group

/-- The values with plates at a dart of the boundary. -/
theorem backCochain_corner {e : Fin (C.plated D).size} (he : (C.plated D).kind e ≠ .glued) :
    S.backCochain.corner e = S.cornerValue (S.liftDart e) :=
  if_neg he

/-- **Crossings seen from outside come back.** -/
theorem crossing_backCochain {d : Fin C.size} (h : S.IsVisible d) :
    (C.plated D).crossing S.backCochain.corner (S.outside d) =
      S.potential d * C.crossing C.faceCorner d * (S.potential (C.boundaryMate d))⁻¹ := by
  have he := S.kind_outside_ne h
  rw [← S.cornerValue_crossing h, crossing, S.backCochain_corner he,
    S.backCochain_corner ((kind_turn_ne_iff _).2 he), S.liftDart_outside h]

/-- An inner edge without mark is crossed as the potentials say. -/
theorem crossing_of_isInner {d : Fin C.size} (h : S.IsInner d) (hu : C.mark d = false) :
    S.potential d * C.crossing C.faceCorner d * (S.potential (C.boundaryMate d))⁻¹ = 1 := by
  have hp : S.potential (C.turn d) = S.potential (C.boundaryMate d) := by
    obtain ⟨k, x, hx, hm, rfl⟩ := h
    refine S.potential_next (.inr ?_)
    rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hm.2]
    exact S.kind_emb_of_isOffChain hm
  have h' := S.cornerValue_turn h hu
  rw [cornerValue, cornerValue, hp] at h'
  rw [crossing]
  calc S.potential d * (C.faceCorner d * (C.faceCorner (C.turn d))⁻¹) *
        (S.potential (C.boundaryMate d))⁻¹
      = (S.potential d * C.faceCorner d) *
          (S.potential (C.boundaryMate d) * C.faceCorner (C.turn d))⁻¹ := by group
    _ = 1 := by rw [h', mul_inv_cancel]

/-- The slide to another dart of the same line, by the potentials. -/
theorem slide_emb {x y : Fin (S.part k).size}
    (h : Relation.EqvGen ((S.part k).IsLineStep (S.out k)) x y) :
    C.Slide (S.emb k x) ((S.partPotential k x)⁻¹ * S.partPotential k y) (S.emb k y)
      ((S.partPotential k ((S.part k).boundaryMate y))⁻¹ *
        S.partPotential k ((S.part k).boundaryMate x)) := by
  induction h with
  | refl x => simpa using Slide.refl (S.emb k x)
  | symm x y _ ih => simpa using ih.symm
  | trans x y z _ _ ih ih' =>
    convert ih.trans ih' using 1 <;> group
  | rel d y h =>
    obtain ⟨x, hdx, hxd, hne, rfl, hd, hd', hx, hx'⟩ := h
    have sec : ∀ {u v}, (S.part k).IsOffChain (S.out k) u →
        (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate u) →
        (S.part k).IsOffChain (S.out k) v →
        (S.part k).IsOffChain (S.out k) ((S.part k).boundaryMate v) →
        (S.part k).Sector u v → C.Sector (S.emb k u) (S.emb k v) ∧
          C.faceCorner (S.emb k v) * (C.faceCorner (C.turn (S.emb k u)))⁻¹ =
            (S.partPotential k v)⁻¹ * S.partPotential k ((S.part k).boundaryMate u) := by
      intro u v hu hu' hv hv' huv
      obtain ⟨n, hn, e, hfree⟩ := S.turn_path (S.turn_emb hu hu') hu' huv
      refine ⟨⟨(S.mark_emb k u hu hu').symm.trans huv.1, (S.mark_emb k v hv hv').symm.trans huv.2.1,
        n, hn, e, fun i h₁ h₂ => (hfree i h₁ h₂).2⟩, ?_⟩
      have hc := S.cornerValue_pow hn hfree
      rw [e, cornerValue, cornerValue, S.turn_emb hu hu'] at hc
      simp only [potential, byPart_emb, turn_apply, S.partPotential_next hu'] at hc
      rw [S.turn_emb hu hu', turn_apply, eq_inv_mul_iff_mul_eq.2 hc]
      group
    obtain ⟨s₁, c₁⟩ := sec hx hx' hd hd' hxd
    obtain ⟨s₂, c₂⟩ := sec hd hd' hx hx' hdx
    have hs := Slide.vertex s₂ s₁ fun e => hne (S.emb_injective k e)
    rw [S.boundaryMate_emb hx.2 (by rw [hx.1]; exact nofun) hx'.2, c₁, c₂] at hs
    rwa [boundaryMate_boundaryMate]

end NormalSurfaces.Knottedness.PatternedComplex.CollapseSetting
