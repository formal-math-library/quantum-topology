/-
The operator of a framed link of the boundary does not depend on the level of the collar at
which the copy of the link is placed.
-/
import Canon.Lemmas.Skein.BoundaryLinkOperator
import Canon.Lemmas.Skein.Functoriality

/-!
# The operator of a framed link of the boundary: the level of the copy

For an end collar `e : F × ℝ → M` and `c ≥ 0`, the raised map `(x, t) ↦ e (x, t + c)` is again an
end collar.  For `c ≥ 1` it defines the same operators of framed links of the boundary, and the
copy of the framed link `Φ` may be placed at any level `ℓ ≥ c + 1` of the collar, as long as the
framed link acted upon does not meet the part of the collar above the level `c`.

## Main results

* `Skein.IsCollarOfEnd.raise`: the raised collar `(x, t) ↦ e (x, t + c)`, `c ≥ 0`, is an end
  collar.
* `Skein.IsCollarOfEnd.boundaryLinkOperator_raise`: for `c ≥ 1` the raised collar has the same
  operators.
* `Skein.IsCollarOfEnd.exists_boundaryLinkOperator_mk_level`: the class of a framed link `L` off
  `e (F × [c, ∞))` goes to the class of `e (Φ × {ℓ}) ∪ L`, for every `ℓ ≥ c + 1`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

namespace Collar

/-- The height profile `t ↦ 1 + e ^ t + a` is smooth. -/
theorem contDiff_lift_add (a : ℝ) : ContDiff ℝ ∞ fun t => lift t + a :=
  contDiff_lift.add contDiff_const

/-- The profile `t ↦ 1 + e ^ t + a` has positive derivative. -/
theorem deriv_lift_add_pos (a t : ℝ) : 0 < deriv (fun s => lift s + a) t := by
  rw [deriv_add_const]
  exact deriv_lift_pos t

/-- The value of the profile `lift` at `0` is `2`. -/
theorem lift_zero : lift 0 = 2 := by
  unfold lift
  rw [Real.exp_zero]
  norm_num

omit [TopologicalSpace F] [TopologicalSpace M] in
/-- The image of `S × {0}` under the collar followed by the profile `t ↦ 1 + e ^ t + a` is the
copy of `S` at the level `2 + a`. -/
theorem image_lift_add_prod_zero (e : F × ℝ → M) (S : Set F) (a : ℝ) :
    (fun p : F × ℝ => e (p.1, lift p.2 + a)) '' (S ×ˢ {0}) = e '' (S ×ˢ {2 + a}) := by
  ext w
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    refine ⟨(x, 2 + a), ⟨hx, rfl⟩, ?_⟩
    rw [ht']
    show e (x, 2 + a) = e (x, lift 0 + a)
    rw [lift_zero]
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = 2 + a := ht
    refine ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩
    rw [ht']
    show e (x, lift 0 + a) = e (x, 2 + a)
    rw [lift_zero]

omit [TopologicalSpace F] [TopologicalSpace M] in
/-- The image of the upper half of the raised collar is the part of the collar above the level
`c`. -/
theorem image_raise (e : F × ℝ → M) (c : ℝ) :
    (fun p : F × ℝ => e (p.1, p.2 + c)) '' {p | 0 ≤ p.2} = e '' {p | c ≤ p.2} := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : (0 : ℝ) ≤ p.2 := hp
    exact ⟨(p.1, p.2 + c), show c ≤ p.2 + c by linarith, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : c ≤ p.2 := hp
    exact ⟨(p.1, p.2 - c), show (0 : ℝ) ≤ p.2 - c by linarith, by
      show e (p.1, p.2 - c + c) = e p
      rw [sub_add_cancel]⟩

end Collar

variable (R : Type*) [CommRing R] (A : Rˣ)

namespace IsCollarOfEnd

/-- **Raising an end collar.**  For `c ≥ 0` the map `(x, t) ↦ e (x, t + c)` is an end collar,
if `e` is one. -/
theorem raise (h : IsCollarOfEnd oF o e) {c : ℝ} (hc : 0 ≤ c) :
    IsCollarOfEnd oF o (fun p : F × ℝ => e (p.1, p.2 + c)) := by
  have hsm : ContDiff ℝ ∞ fun t : ℝ => t + c := contDiff_id.add contDiff_const
  have hd : ∀ t : ℝ, 0 < deriv (fun s : ℝ => s + c) t := fun t => by
    rw [deriv_add_const, deriv_id'']
    exact one_pos
  have hshift : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + c :=
    (⟨Equiv.addRight c, hsm.contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ).isLocalDiffeomorph
  have hloc : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) fun t : ℝ => t + c) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl I F ∞).isLocalDiffeomorph hshift
  refine ⟨fun p => IsLocalDiffeomorphAt.comp I' M (hloc p) (h.1 _),
    Collar.injective_level h.2.1 hd, Collar.preserves_level h.1.contMDiff h.2.2.1 hsm hd, ?_⟩
  rw [Collar.image_raise]
  obtain ⟨t, ht, hpre⟩ := h.isOpenEmbedding.isInducing.isClosed_iff.1
    (show IsClosed {p : F × ℝ | c ≤ p.2} from isClosed_le continuous_const continuous_snd)
  have heq : e '' {p | c ≤ p.2} = t ∩ e '' {p | 0 ≤ p.2} := by
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : c ≤ p.2 := hp
      exact ⟨by rw [← mem_preimage, hpre]; exact hp, p, show (0 : ℝ) ≤ p.2 by linarith, rfl⟩
    · rintro ⟨hw, p, -, rfl⟩
      exact ⟨p, by rw [← hpre]; exact hw, rfl⟩
  rw [heq]
  exact ht.inter h.2.2.2

/-- **The raised collar has the same operators.**  For `c ≥ 1` the operator of a framed link
`Φ` of the surface along the raised collar `(x, t) ↦ e (x, t + c)` is its operator along `e`. -/
theorem boundaryLinkOperator_raise [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e) {c : ℝ}
    (hc : 1 ≤ c)
    (h' : IsCollarOfEnd oF o (fun p : F × ℝ => e (p.1, p.2 + c))) (Φ : FramedLink I F) :
    boundaryLinkOperator h' R A Φ = boundaryLinkOperator h R A Φ := by
  refine h.eq_boundaryLinkOperator R A Φ fun L K hK => ?_
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  have hsm := Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2
  have hsi := Collar.injective_shrink (e := e) h.2.1
  have hsp := Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2
  -- the shrunk copy of `L`
  have hL' : ((L.map (Collar.shrink e) : FramedLink I' M) : Set M) =
      Collar.shrink e '' (L : Set M) := FramedLink.coe_map hsm hsi hsp L
  have hmk : SkeinModule.mk o R A (L.map (Collar.shrink e)) = SkeinModule.mk o R A L := by
    rw [← SkeinModule.map_mk hsm hsi hsp, Collar.map_shrink R A h.1 h.2.1 h.2.2.1 h.2.2.2]
    rfl
  have hoff : ∀ {S : Set ℝ}, (∀ s ∈ S, (1 : ℝ) ≤ s) →
      Disjoint (e '' {p | p.2 ∈ S}) ((L.map (Collar.shrink e) : FramedLink I' M) : Set M) :=
    fun hS => by
      rw [hL']
      exact Collar.disjoint_image_push h.2.1 Collar.squeeze_lt_one hS _
  -- the copy of `Φ` at the level `2 + c`
  have hj : ∀ t : ℝ, Collar.lift t + c ∈ Ioi (1 : ℝ) := fun t => by
    have := Collar.one_lt_lift t
    show (1 : ℝ) < Collar.lift t + c
    linarith
  have hK1 := FramedLink.coe_map_union (o := thickenedOrientation oF) (o' := o)
    (Collar.contMDiff_level h.1.contMDiff (Collar.contDiff_lift_add c))
    (Collar.injective_level h.2.1 (Collar.deriv_lift_add_pos c))
    (Collar.preserves_level h.1.contMDiff h.2.2.1 (Collar.contDiff_lift_add c)
      (Collar.deriv_lift_add_pos c)) Φ₀
    (L' := L.map (Collar.shrink e))
    ((hoff fun s hs => (show (1 : ℝ) < s from hs).le).mono_left (Collar.range_level_subset hj))
  have hop : boundaryLinkOperator h' R A Φ (SkeinModule.mk o R A (L.map (Collar.shrink e))) =
      SkeinModule.mk o R A ((Φ₀.map fun p : F × ℝ => e (p.1, Collar.lift p.2 + c)).union
        (L.map (Collar.shrink e))) := by
    refine h'.boundaryLinkOperator_mk_of_disjoint R A Φ ?_ ?_
    · rw [Collar.image_raise]
      exact hoff fun s hs => hc.trans hs
    · rw [hK1, hΦ₀, Collar.image_lift_add_prod_zero]
      congr 1
      ext w
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 2 + c := ht
        exact ⟨(x, 2), ⟨hx, rfl⟩, by rw [ht']⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 2 := ht
        exact ⟨(x, 2 + c), ⟨hx, rfl⟩, by rw [ht']⟩
  rw [← hmk, hop]
  -- the copy is moved down to the level `2`
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (Collar.contDiff_lift_add c) Collar.contDiff_lift (Collar.deriv_lift_add_pos c)
    Collar.deriv_lift_pos (S := Ioi 1) (fun u t => ?_)
    (hoff fun s hs => (show (1 : ℝ) < s from hs).le) Φ₀ hK1 ?_
  · have hlt := Height.lt_mix (h₀ := fun t => Collar.lift t + c) (h₁ := Collar.lift) (hj t)
      (Collar.one_lt_lift t) u
    show (1 : ℝ) < _
    linarith
  · rw [hK, hL', hΦ₀, ← Collar.outer_image_prod_zero]
    rfl

/-- **The copy of the boundary link at a high level.**  Let the framed link `L` of `M` miss the
part `e (F × [c, ∞))` of the collar, where `c ≥ 1`.  For every level `ℓ ≥ c + 1`, the operator
of a framed link `Φ` of the surface sends the class of `L` to the class of the union of `L` with
the copy `e (Φ × {ℓ})` of `Φ`. -/
theorem exists_boundaryLinkOperator_mk_level [T2Space F] [T2Space M] (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F)
    {L : FramedLink I' M} {c ℓ : ℝ} (hc : 1 ≤ c) (hℓ : c + 1 ≤ ℓ)
    (hL : Disjoint (e '' {p | c ≤ p.2}) (L : Set M)) :
    ∃ K : FramedLink I' M, (K : Set M) = e '' ((Φ : Set F) ×ˢ {ℓ}) ∪ (L : Set M) ∧
      boundaryLinkOperator h R A Φ (SkeinModule.mk o R A L) = SkeinModule.mk o R A K := by
  have h' := h.raise (zero_le_one.trans hc)
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  have hoff : Disjoint (e '' {p | p.2 ∈ Ioi c}) (L : Set M) :=
    hL.mono_left (image_mono fun p hp => (show c < p.2 from hp).le)
  have hj : ∀ a : ℝ, c ≤ 1 + a → ∀ t : ℝ, Collar.lift t + a ∈ Ioi c := fun a ha t => by
    have := Collar.one_lt_lift t
    show c < Collar.lift t + a
    linarith
  have hKa : ∀ a : ℝ, c ≤ 1 + a →
      (((Φ₀.map fun p : F × ℝ => e (p.1, Collar.lift p.2 + a)).union L : FramedLink I' M) :
        Set M) = (fun p : F × ℝ => e (p.1, Collar.lift p.2 + a)) '' (Φ₀ : Set (F × ℝ)) ∪
          (L : Set M) := fun a ha =>
    FramedLink.coe_map_union (o := thickenedOrientation oF) (o' := o)
      (Collar.contMDiff_level h.1.contMDiff (Collar.contDiff_lift_add a))
      (Collar.injective_level h.2.1 (Collar.deriv_lift_add_pos a))
      (Collar.preserves_level h.1.contMDiff h.2.2.1 (Collar.contDiff_lift_add a)
        (Collar.deriv_lift_add_pos a)) Φ₀
      (hoff.mono_left (Collar.range_level_subset (hj a ha)))
  have hc0 : c ≤ 1 + c := by linarith
  have hc1 : c ≤ 1 + (ℓ - 2) := by linarith
  refine ⟨(Φ₀.map fun p : F × ℝ => e (p.1, Collar.lift p.2 + (ℓ - 2))).union L, ?_, ?_⟩
  · rw [hKa _ hc1, hΦ₀, Collar.image_lift_add_prod_zero, show (2 : ℝ) + (ℓ - 2) = ℓ by ring]
  rw [← h.boundaryLinkOperator_raise R A hc h' Φ]
  have hop : boundaryLinkOperator h' R A Φ (SkeinModule.mk o R A L) =
      SkeinModule.mk o R A ((Φ₀.map fun p : F × ℝ => e (p.1, Collar.lift p.2 + c)).union L) := by
    refine h'.boundaryLinkOperator_mk_of_disjoint R A Φ ?_ ?_
    · rw [Collar.image_raise]
      exact hL
    · rw [hKa _ hc0, hΦ₀, Collar.image_lift_add_prod_zero]
      congr 1
      ext w
      constructor
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 2 + c := ht
        exact ⟨(x, 2), ⟨hx, rfl⟩, by rw [ht']⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have ht' : t = 2 := ht
        exact ⟨(x, 2 + c), ⟨hx, rfl⟩, by rw [ht']⟩
  rw [hop]
  refine Collar.mk_eq_of_level_family R A h.1.contMDiff h.2.1 h.2.2.1
    (Collar.contDiff_lift_add c) (Collar.contDiff_lift_add (ℓ - 2))
    (Collar.deriv_lift_add_pos c) (Collar.deriv_lift_add_pos (ℓ - 2)) (S := Ioi c)
    (fun u t => ?_) hoff Φ₀ (hKa _ hc0) (hKa _ hc1)
  have hlt := Height.lt_mix (h₀ := fun t => Collar.lift t + c)
    (h₁ := fun t => Collar.lift t + (ℓ - 2)) (hj c hc0 t) (hj (ℓ - 2) hc1 t) u
  show c < _
  linarith

end IsCollarOfEnd

end Skein
