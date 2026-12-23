import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.FirstLetter

/-!
# Maps of letters

The differential of a letter is a linear map between the rings of the webs for two levels. It is
determined by its values on the bimodule of the crossing, because it commutes with multiplication by
the classes of the other edges.

## Main definitions

* `WebsterWilliamson.IsLetterMap`: maps with these properties.
-/

open Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {n N : ℕ} {μ : Fin n → ℕ} {V V' : Type*} [CommRing V] [Algebra k V]
  [CommRing V'] [Algebra k V']

/-- The pairs of elements such that a linear map commutes with their multiplication. -/
def multipliers (f : V →ₗ[k] V') : Subalgebra k (V × V') where
  carrier := {q | ∀ v, f (q.1 * v) = q.2 * f v}
  mul_mem' {q q'} h h' v := by
    rw [Prod.fst_mul, Prod.snd_mul, mul_assoc, h, h', mul_assoc]
  add_mem' {q q'} h h' v := by
    rw [Prod.fst_add, Prod.snd_add, add_mul, add_mul, map_add, h, h']
  algebraMap_mem' r v := by
    rw [Prod.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]

section Definition

variable {w : List (Fin (n - 1) × Bool)} (t : Fin w.length) {I J : Levels μ w}
  (φ : (levelWeb N μ w I).ring k →ₐ[k] V) (φ' : (levelWeb N μ w J).ring k →ₐ[k] V')
  (f : V →ₗ[k] V')

/-- A linear map for one letter. It commutes with multiplication by the classes of the edges that
are not in the middle of the letter. On the bimodule of the crossing, it is the map of the complex
of the letter. -/
structure IsLetterMap : Prop where
  mem_multipliers (x : Fin (2 * w.length + 2)) (hx : (x : ℕ) ≠ 2 * t + 1)
    (hx' : (x : ℕ) ≠ 2 * t + 2) (p : MvPolynomial (Fin N) k) (hp hp') :
      (φ ((levelWeb N μ w I).edgeClass k x ⟨p, hp⟩),
        φ' ((levelWeb N μ w J).edgeClass k x ⟨p, hp'⟩)) ∈ multipliers f
  up (hw : w[t].2 = false) (i : ℕ) (hI : (I t : ℕ) = i) (hJ : (J t : ℕ) = i + 1)
    (ha : i < endColours (w.take t) μ (lo n w[t].1))
    (hb : i < endColours (w.take t) μ (hi n w[t].1))
    (θ : SquareRing k _ _ i →ₐ[k] V) (θ' : SquareRing k _ _ (i + 1) →ₐ[k] V')
    (hθ : (levelWeb N μ w I).IsCrossing (letterMiddle w t)
      (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r) φ θ)
    (hθ' : (levelWeb N μ w J).IsCrossing (letterMiddle w t)
      (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r) φ' θ') (x) :
    f (θ x) = θ' (squareUp k ha hb x)
  down (hw : w[t].2 = true) (i : ℕ) (hI : (I t : ℕ) = i + 1) (hJ : (J t : ℕ) = i)
    (ha : i < endColours (w.take t) μ (lo n w[t].1))
    (hb : i < endColours (w.take t) μ (hi n w[t].1))
    (θ : SquareRing k _ _ (i + 1) →ₐ[k] V) (θ' : SquareRing k _ _ i →ₐ[k] V')
    (hθ : (levelWeb N μ w I).IsCrossing (letterMiddle w t)
      (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r) φ θ)
    (hθ' : (levelWeb N μ w J).IsCrossing (letterMiddle w t)
      (∑ r ∈ Finset.Iio (lo n w[t].1), endColours (w.take t) μ r) φ' θ') (x) :
    f (θ x) = θ' (squareDown k ha hb x)

end Definition

section FirstLetter

variable [IsDomain k] {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

/-- It is enough to know the classes of the edges. -/
theorem mem_multipliers_of_edgeClass {W : Web N} [Fintype W.Edge] {α : W.ring k →ₐ[k] V}
    {α' : W.ring k →ₐ[k] V'} {f : V →ₗ[k] V'}
    (h : ∀ x p, (α (W.edgeClass k x p), α' (W.edgeClass k x p)) ∈ multipliers f) (z : W.ring k) :
    (α z, α' z) ∈ multipliers f :=
  W.mem_of_forall_edgeClass_mem ((multipliers f).comap (α.prod α')) h z

open levelWeb

variable {i j : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)} {I J : Levels (μ ∘ adjSwap n l.1) w}

/-! ### Maps of the other letters -/

section Rest

variable {s : Fin w.length} {φ : (levelWeb N μ (l :: w) (.cons i I)).ring k →ₐ[k] V}
  {φ' : (levelWeb N μ (l :: w) (.cons i J)).ring k →ₐ[k] V'} {f : V →ₗ[k] V'}

/-- The map of another letter is linear for the ring of the first letter. -/
theorem IsLetterMap.fromFirst_mem (hN : ∑ a, μ a = N)
    (h : IsLetterMap (w := l :: w) s.succ φ φ' f) (z : LetterRing k μ l.1 i) :
    (φ (fromFirst k hN i I z), φ' (fromFirst k hN i J z)) ∈ multipliers f := by
  let W₁ := openWeb (N := N) (letterStarts μ l.1 i)
  change (φ ((toFirst i I).ringMap k ((firstLetterEquiv k hN i).symm z)),
    φ' ((toFirst i J).ringMap k ((firstLetterEquiv k hN i).symm z))) ∈ multipliers f
  refine mem_multipliers_of_edgeClass (W := W₁) (α := φ.comp ((toFirst i I).ringMap k))
    (α' := φ'.comp ((toFirst i J).ringMap k)) (fun x p ↦ ?_) _
  have key (x : Fin 4) (hx : (x : ℕ) < 3) (p : blockInvariants k (W₁.edge x)) :
      (φ ((toFirst i I).ringMap k (W₁.edgeClass k x p)),
        φ' ((toFirst i J).ringMap k (W₁.edgeClass k x p))) ∈ multipliers f := by
    have hp (I : Levels (μ ∘ adjSwap n l.1) w) := blockInvariants_mono
      (Web.Hom.edge_eq (toFirst (N := N) (l := l) i I) x) p.2
    have e (I : Levels (μ ∘ adjSwap n l.1) w) :=
      (toFirst (N := N) (l := l) i I).ringMap_edgeClass (R := k) x p (hp I)
    have := h.mem_multipliers (⟨0 + x, by omega⟩ : Fin (2 * (w.length + 1) + 2))
      (by simp; omega) (by simp; omega) p.1 (hp I) (hp J)
    exact (congrArg (· ∈ multipliers f) (congrArg₂ Prod.mk (congrArg φ (e I))
      (congrArg φ' (e J)))).mpr this
  by_cases hx : (x : Fin 4).val < 3
  · exact key x hx p
  · obtain rfl : x = (3 : Fin 4) := Fin.ext (by
      have := (x : Fin 4).2
      change (x : Fin 4).val = 3
      omega)
    have hv : p.1 ∈ blockInvariants k (W₁.vertex (2 : Fin 3)) :=
      blockInvariants_mono (fun _ _ h ↦ openWeb.edge_last_eq_iff.2 h) p.2
    exact (congrArg (fun y ↦ (φ ((toFirst i I).ringMap k y), φ' ((toFirst i J).ringMap k y)) ∈
      multipliers f) (W₁.edgeClass_left_eq_right _ hv)).mp
        (key (2 : Fin 4) (by decide) ⟨p.1, blockInvariants_mono (W₁.vertex_eq_of_left _) hv⟩)

theorem isCrossing_of_fromRest {o a b c : ℕ} {θ : SquareRing k a b c →ₐ[k] V}
    (h : (levelWeb N _ w I).IsCrossing (letterMiddle w s) o (φ.comp (fromRest k i I)) θ) :
    (levelWeb N μ (l :: w) (.cons i I)).IsCrossing (letterMiddle (l :: w) s.succ) o φ θ := by
  have hv : (toRest (N := N) (l := l) i I).vertex (letterMiddle w s) =
      letterMiddle (l :: w) s.succ := Fin.ext (by
    change 2 + (2 * (s : ℕ) + 1) = 2 * ((s : ℕ) + 1) + 1
    omega)
  exact hv ▸ h.of_ringMap (toRest i I)

/-- The map of another letter is one for the web of the other letters. -/
theorem IsLetterMap.comp_fromRest (h : IsLetterMap (w := l :: w) s.succ φ φ' f) :
    IsLetterMap (I := I) (J := J) s (φ.comp (fromRest k i I)) (φ'.comp (fromRest k i J)) f where
  mem_multipliers x hx hx' p hp hp' := by
    have hq := blockInvariants_mono (Web.Hom.edge_eq (toRest (N := N) (l := l) i I) x) hp
    have hq' := blockInvariants_mono (Web.Hom.edge_eq (toRest (N := N) (l := l) i J) x) hp'
    have e := (toRest (N := N) (l := l) i I).ringMap_edgeClass (R := k) x ⟨p, hp⟩ hq
    have e' := (toRest (N := N) (l := l) i J).ringMap_edgeClass (R := k) x ⟨p, hp'⟩ hq'
    have := h.mem_multipliers (⟨2 + x, by omega⟩ : Fin (2 * (w.length + 1) + 2))
      (by simp; omega) (by simp; omega) p hq hq'
    exact (congrArg (· ∈ multipliers f) (congrArg₂ Prod.mk (congrArg φ e)
      (congrArg φ' e'))).mpr this
  up hw i hI hJ ha hb θ θ' hθ hθ' := h.up hw i hI hJ ha hb θ θ' (isCrossing_of_fromRest hθ)
    (isCrossing_of_fromRest hθ')
  down hw i hI hJ ha hb θ θ' hθ hθ' := h.down hw i hI hJ ha hb θ θ' (isCrossing_of_fromRest hθ)
    (isCrossing_of_fromRest hθ')

end Rest

/-! ### Maps of the first letter -/

variable {φ : (levelWeb N μ (l :: w) (.cons i I)).ring k →ₐ[k] V}
  {φ' : (levelWeb N μ (l :: w) (.cons j I)).ring k →ₐ[k] V'} {f : V →ₗ[k] V'}

/-- The map of the first letter is linear for the ring of the other letters. -/
theorem IsLetterMap.fromRest_mem (h : IsLetterMap (w := l :: w) (0 : Fin (w.length + 1)) φ φ' f)
    (z : (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k) :
    (φ (fromRest k i I z), φ' (fromRest k j I z)) ∈ multipliers f := by
  let W₂ := levelWeb N (μ ∘ adjSwap n l.1) w I
  refine mem_multipliers_of_edgeClass (W := W₂) (α := φ.comp (fromRest k i I))
    (α' := φ'.comp (fromRest k j I)) (fun x p ↦ ?_) z
  have key (x : Fin (2 * w.length + 2)) (hx : x ≠ 0) (p : blockInvariants k (W₂.edge x)) :
      (φ (fromRest k i I (W₂.edgeClass k x p)), φ' (fromRest k j I (W₂.edgeClass k x p))) ∈
        multipliers f := by
    have hp (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) := blockInvariants_mono
      (Web.Hom.edge_eq (toRest (N := N) (l := l) i I) x) p.2
    have e (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) :=
      (toRest (N := N) (l := l) i I).ringMap_edgeClass (R := k) x p (hp i)
    have hx' : (x : ℕ) ≠ 0 := fun h ↦ hx (Fin.ext h)
    have := h.mem_multipliers (⟨2 + x, by omega⟩ : Fin (2 * (w.length + 1) + 2))
      (by simp; omega) (by simp; omega) p.1 (hp i) (hp j)
    exact (congrArg (· ∈ multipliers f) (congrArg₂ Prod.mk (congrArg φ (e i))
      (congrArg φ' (e j)))).mpr this
  by_cases hx : x = (0 : Fin (2 * w.length + 2))
  · subst hx
    have hv : p.1 ∈ blockInvariants k (W₂.vertex (0 : Fin (2 * w.length + 1))) :=
      blockInvariants_mono (fun _ _ h ↦ openWeb.edge_zero_eq_iff.2 h) p.2
    have := key (1 : Fin (2 * w.length + 2)) (by simp)
      ⟨p.1, blockInvariants_mono (W₂.vertex_eq_of_right (0 : Fin (2 * w.length + 1))) hv⟩
    exact (congrArg (fun y ↦ (φ (fromRest k i I y), φ' (fromRest k j I y)) ∈ multipliers f)
      (W₂.edgeClass_left_eq_right _ hv)).mpr this
  · exact key x hx p

variable (hN : ∑ a, μ a = N)

/-- The map of the first letter is linear for the variables of the other strands. -/
theorem IsLetterMap.other_mem (h : IsLetterMap (w := l :: w) (0 : Fin (w.length + 1)) φ φ' f)
    (g : MvPolynomial (OtherVar μ l.1) k) :
    (φ (fromFirst k hN i I (LetterRing.other k μ l.1 i g)),
      φ' (fromFirst k hN j I (LetterRing.other k μ l.1 j g))) ∈ multipliers f := by
  let a (i) := (fromFirst k hN i I).comp (LetterRing.other k μ l.1 i)
  let S := (multipliers f).comap ((φ.comp (a i)).prod (φ'.comp (a j)))
  suffices h : Algebra.adjoin k (Set.range MvPolynomial.X) ≤ S from
    h (MvPolynomial.adjoin_range_X (R := k) ▸ Algebra.mem_top)
  refine Algebra.adjoin_le ?_
  rintro _ ⟨y, rfl⟩
  have h₀ (i : ℕ) : cableVar k μ hN y.1 ∈
      blockInvariants k ((openWeb (letterStarts μ l.1 i)).edge (0 : Fin 4)) :=
    blockInvariants_mono (fun _ _ h ↦ (intervals_colourStarts_eq_iff hN).1
      (openWeb.edge_zero_eq_iff.1 h)) (blockVar_mem_blockInvariants _ _)
  have hp (i) := blockInvariants_mono
    (Web.Hom.edge_eq (toFirst (N := N) (l := l) i I) (0 : Fin 4)) (h₀ i)
  have e (i) : a i (MvPolynomial.X y) = (levelWeb N μ (l :: w) (.cons i I)).edgeClass k
      (⟨0 + 0, by omega⟩ : Fin (2 * (w.length + 1) + 2)) ⟨_, hp i⟩ := by
    refine .trans ?_ ((toFirst i I).ringMap_edgeClass (0 : Fin 4) ⟨_, h₀ i⟩ (hp i))
    refine (congrArg (fromFirst k hN i I) ?_).trans (fromFirst_firstLetterEquiv k hN i I _)
    exact (LetterRing.leftVar_other y).symm.trans
      ((agree_firstLetterEquiv k hN i).apply_left (isLetterWeb_letterStarts i) y.1 (h₀ i)).symm
  exact (congrArg (· ∈ multipliers f) (congrArg₂ Prod.mk (congrArg φ (e i))
    (congrArg φ' (e j)))).mpr (h.mem_multipliers (⟨0 + 0, by omega⟩ :
      Fin (2 * (w.length + 1) + 2)) (by simp) (by simp) _ (hp i) (hp j))

/-- The bimodule of the crossing of the first letter, in the ring of the web. -/
theorem isCrossing_fromFirst (φ : (levelWeb N μ (l :: w) (.cons i I)).ring k →ₐ[k] V) :
    (levelWeb N μ (l :: w) (.cons i I)).IsCrossing
      (letterMiddle (l :: w) (0 : Fin (w.length + 1))) (∑ r ∈ Finset.Iio (lo n l.1), μ r) φ
      ((φ.comp (fromFirst k hN i I)).comp (LetterRing.square k μ l.1 i)) := by
  have h := ((agree_firstLetterEquiv k hN i).comp (φ.comp (fromFirst k hN i I))).isCrossing
  have e : (φ.comp (fromFirst k hN i I)).comp (firstLetterEquiv k hN i).toAlgHom =
      φ.comp ((toFirst i I).ringMap k) :=
    AlgHom.ext fun x ↦ congrArg φ (fromFirst_firstLetterEquiv k hN i I x)
  rw [e] at h
  exact h.of_ringMap (toFirst i I)

omit [IsDomain k] in
theorem apply_mul_of_mem_multipliers {S : Type*} [CommRing S] [Algebra k S] {j : Fin (n - 1)}
    {i i' : ℕ} {α : LetterRing k μ j i →ₐ[k] V} {α' : LetterRing k μ j i' →ₐ[k] V'}
    {β : S →ₐ[k] V} {β' : S →ₐ[k] V'} {D : LetterRing k μ j i →ₗ[k] LetterRing k μ j i'}
    {d : SquareRing k (μ (lo n j)) (μ (hi n j)) i → SquareRing k (μ (lo n j)) (μ (hi n j)) i'}
    (hD : ∀ x g, D (LetterRing.square k μ j i x * LetterRing.other k μ j i g) =
      LetterRing.square k μ j i' (d x) * LetterRing.other k μ j i' g)
    (hα : ∀ g, (α (LetterRing.other k μ j i g), α' (LetterRing.other k μ j i' g)) ∈ multipliers f)
    (hβ : ∀ y, (β y, β' y) ∈ multipliers f)
    (hd : ∀ x, f (α (LetterRing.square k μ j i x)) = α' (LetterRing.square k μ j i' (d x)))
    (z : LetterRing k μ j i) (y : S) : f (α z * β y) = α' (D z) * β' y := by
  induction z using LetterRing.induction with
  | mul x g =>
    rw [hD, map_mul α, map_mul α', mul_assoc, mul_assoc, mul_comm (α _), mul_comm (α' _), ← hd]
    exact mul_mem (hα g) (hβ y) _
  | add x z hx hz => rw [map_add, map_add, map_add, add_mul, map_add, hx, hz, add_mul]

variable (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1))))

/-- The map of a negative first letter. -/
theorem IsLetterMap.apply_up (hl : l.2 = false)
    {φ : (levelWeb N μ (l :: w) (.cons i.castSucc I)).ring k →ₐ[k] V}
    {φ' : (levelWeb N μ (l :: w) (.cons i.succ I)).ring k →ₐ[k] V'}
    (h : IsLetterMap (w := l :: w) (0 : Fin (w.length + 1)) φ φ' f)
    (z : LetterRing k μ l.1 i) (y : (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k) :
    f (φ (fromFirst k hN i.castSucc I z * fromRest k i.castSucc I y)) =
      φ' (fromFirst k hN i.succ I (LetterRing.up k (i := i) (by omega) (by omega) z) *
        fromRest k i.succ I y) := by
  rw [map_mul φ, map_mul φ']
  exact apply_mul_of_mem_multipliers (α := φ.comp (fromFirst k hN i.castSucc I))
    (α' := φ'.comp (fromFirst k hN i.succ I)) (β := φ.comp (fromRest k i.castSucc I))
    (β' := φ'.comp (fromRest k i.succ I)) (LetterRing.up_mul _ _) (h.other_mem hN) h.fromRest_mem
    (h.up hl i rfl rfl (lt_min_iff.1 i.2).1 (lt_min_iff.1 i.2).2 _ _ (isCrossing_fromFirst hN φ)
      (isCrossing_fromFirst hN φ')) z y

/-- The map of a positive first letter. -/
theorem IsLetterMap.apply_down (hl : l.2 = true)
    {φ : (levelWeb N μ (l :: w) (.cons i.succ I)).ring k →ₐ[k] V}
    {φ' : (levelWeb N μ (l :: w) (.cons i.castSucc I)).ring k →ₐ[k] V'}
    (h : IsLetterMap (w := l :: w) (0 : Fin (w.length + 1)) φ φ' f)
    (z : LetterRing k μ l.1 (i + 1)) (y : (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k) :
    f (φ (fromFirst k hN i.succ I z * fromRest k i.succ I y)) =
      φ' (fromFirst k hN i.castSucc I (LetterRing.down k (i := i) (by omega) (by omega) z) *
        fromRest k i.castSucc I y) := by
  rw [map_mul φ, map_mul φ']
  exact apply_mul_of_mem_multipliers (α := φ.comp (fromFirst k hN i.succ I))
    (α' := φ'.comp (fromFirst k hN i.castSucc I)) (β := φ.comp (fromRest k i.succ I))
    (β' := φ'.comp (fromRest k i.castSucc I)) (LetterRing.down_mul _ _) (h.other_mem hN)
    h.fromRest_mem (h.down hl i rfl rfl (lt_min_iff.1 i.2).1 (lt_min_iff.1 i.2).2 _ _
      (isCrossing_fromFirst hN φ) (isCrossing_fromFirst hN φ')) z y

end FirstLetter

end WebsterWilliamson
