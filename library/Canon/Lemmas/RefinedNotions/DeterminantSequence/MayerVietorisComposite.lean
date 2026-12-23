/-
The determinant line of a composite surface and the Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.MayerVietorisValue
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.PowerProducts

/-!
# Composite surfaces and the Mayer–Vietoris sequence

The total space `Z` of a composite of surfaces consists of the total spaces `S` and `T` of its
pieces, and their common part `A` are the outgoing collars of the earlier piece.  The isomorphism of
determinant lines by which sections are multiplied is the determinant of the Mayer–Vietoris sequence
`0 → H⁰(Z) → H⁰(S) × H⁰(T) → H⁰(A) → H¹(Z) → H¹(S) × H¹(T) → 0`.

## Main definitions

* `RefinedNotions.DeterminantSequence.IsMayerVietoris`: the isomorphism of lines that the sequence
  gives.

## Main statements

* `RefinedNotions.DeterminantSequence.isMayerVietoris_composite`
-/

open AlgebraicTopology hiding restrictPair
open ChainFactorization DetCohomology Function Module Set StatementNotions StatementNotions.OpenModuli
open Topology
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DeterminantSequence

section Parts

variable {S T Z Y Y' : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z]
  [TopologicalSpace Y] [TopologicalSpace Y'] {A : Set S} {B : Set T} {C : Set Z} {f : C(S, Z)}
  {g : C(T, Z)}

/-- Maps to the image of an embedding lift. -/
theorem exists_lift {u : C(Y', S)} (hu : IsOpenEmbedding u) {j : C(Y, S)}
    (hj : ∀ y, j y ∈ range u) : ∃ v : C(Y, Y'), ∀ y, u (v y) = j y :=
  let e := hu.isEmbedding.toHomeomorph
  ⟨⟨fun y => e.symm ⟨j y, hj y⟩, e.symm.continuous.comp (j.continuous.subtype_mk _)⟩,
    fun _ => congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A part of a space can be replaced by a space that is homeomorphic to it. -/
theorem isPairGluing_of_range_eq {j : C(Y, S)}
    (h : IsPairGluing A (∅ : Set Y) (∅ : Set S) (.id S : C(S, S)) j) {u : C(Y', S)}
    (hu : IsOpenEmbedding u) (hr : range j = range u) :
    IsPairGluing A (∅ : Set Y') (∅ : Set S) (.id S : C(S, S)) u where
  left := .id
  right := hu
  mem_range z := .inl ⟨z, rfl⟩
  isOpen := isOpen_empty
  mem_left x := (h.mem_left x).trans (or_congr_right (iff_of_eq (congrArg (x ∈ ·) hr)))
  mem_right _ := .rfl
  exists_cocycle c := by
    obtain ⟨v, hv⟩ := exists_lift hu fun y => hr ▸ mem_range_self (f := j) y
    obtain ⟨c', hc'⟩ := h.exists_cocycle ((relRestrict v (mapsTo_empty v ∅)).φ₁ c)
    refine ⟨c', fun p q hpq => ?_⟩
    have hp (t) : p t ∈ range j := hr ▸ ⟨q t, (hpq t).symm⟩
    refine (hc' p (liftPath h.right p hp) fun t => (apply_liftPath h.right p hp t).symm).trans ?_
    refine VanKampen.congr_of_forall_eq c.1 ((liftPath h.right p hp).map v.continuous) q
      fun t => hu.injective ?_
    exact (hv _).trans ((apply_liftPath h.right p hp t).trans (hpq t))

/-- If `C` lies in the second piece, the two pieces have the part `A` in common. -/
theorem isPairGluing_of_subset (h : IsPairGluing A B C f g) (hC : C ⊆ range g) (hA : HasPart A) :
    IsPairGluing A (∅ : Set T) (∅ : Set Z) f g where
  left := h.left
  right := h.right
  mem_range := h.mem_range
  isOpen := isOpen_empty
  mem_left x := (h.mem_left x).trans ⟨fun hx => .inr (hx.elim (@hC _) id), .imp_left False.elim⟩
  mem_right _ := .rfl
  exists_cocycle c := by
    obtain ⟨k, hk⟩ := exists_lift h.right (j := f.comp ((ContinuousMap.id S).restrict A))
      fun x => ((h.mem_left x).1 x.2).elim (@hC _) id
    obtain ⟨e, he⟩ := hA.exists_cocycle ((relRestrict k (mapsTo_empty k ∅)).φ₁ c)
    refine ⟨e, fun p q hpq => ?_⟩
    have hp (t) : p t ∈ A := (h.mem_left _).2 (.inr ⟨q t, (hpq t).symm⟩)
    refine (he p (p.subtypeMk hp) fun t => rfl).trans ?_
    exact VanKampen.congr_of_forall_eq c.1 ((p.subtypeMk hp).map k.continuous) q
      fun t => h.right.injective ((hk _).trans (hpq t))

/-- The common part of two pieces as a part of the second one. -/
def partMap (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) : C(A, T) :=
  (exists_lift h.right (j := f.comp ((ContinuousMap.id S).restrict A))
    fun x => ((h.mem_left x).1 x.2).resolve_left id).choose

theorem apply_partMap (h : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) (x : A) :
    g (partMap h x) = f x :=
  (exists_lift h.right (j := f.comp ((ContinuousMap.id S).restrict A))
    fun x => ((h.mem_left x).1 x.2).resolve_left id).choose_spec x

theorem isOpenEmbedding_restrictPair (h : IsPairGluing A B C f g) :
    IsOpenEmbedding (restrictPair g h.mapsTo_right) := by
  have hB : IsOpen B := by
    rw [show B = g ⁻¹' C from Set.ext h.mem_right]
    exact h.isOpen.preimage g.continuous
  exact .of_comp _ h.isOpen.isOpenEmbedding_subtypeVal
    (h.right.comp hB.isOpenEmbedding_subtypeVal)

theorem surjective_restrictPair (h : IsPairGluing A B C f g) (hC : C ⊆ range g) :
    Surjective (restrictPair g h.mapsTo_right) := by
  rintro ⟨z, hz⟩
  obtain ⟨y, rfl⟩ := hC hz
  exact ⟨⟨y, (h.mem_right y).2 hz⟩, rfl⟩

/-- An orientation of `Z` is the product of those of the pair `(S, A)` and of `T`. -/
theorem isProduct_of_subset (h : IsPairGluing A B C f g) (hC : C ⊆ range g)
    (h₀ : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) (hB : HasPart B) (hC' : HasPart C)
    (hq : (relRestrict (restrictPair g h.mapsTo_right) (mapsTo_empty _ (∅ : Set C))).IsQuis)
    {P : Orient A} {P' : Orient B} {P'' : Orient C} {γ : Orient (∅ : Set C)}
    {τ : Orient (∅ : Set T)} {ζ : Orient (∅ : Set Z)}
    (H : IsProduct h.extension (relRestrict g h.mapsTo_right) P.toLine P'.toLine P''.toLine)
    (hτ : IsProduct hB.extension (relRestrict ((ContinuousMap.id T).restrict B) hB.mapsTo_right)
      P'.toLine (γ.map hq).toLine τ.toLine)
    (hζ : IsProduct hC'.extension (relRestrict ((ContinuousMap.id Z).restrict C) hC'.mapsTo_right)
      P''.toLine γ.toLine ζ.toLine) :
    IsProduct h₀.extension (relRestrict g h₀.mapsTo_right) P.toLine τ.toLine ζ.toLine := by
  have h₁ : IsPairGluing C (∅ : Set B) (∅ : Set Z) (.id Z : C(Z, Z))
      (g.comp ((ContinuousMap.id T).restrict B)) := by
    refine isPairGluing_of_range_eq hC' (h.right.comp hB.right) (Set.ext fun z => ⟨?_, ?_⟩)
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨y, hy⟩ := surjective_restrictPair h hC ⟨z, hz⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨_, h.mapsTo_right y.2⟩, rfl⟩
  have h₂ := (hC'.isProduct_map_iff h₁ (u := .id Z) (v := restrictPair g h.mapsTo_right)
    (w := .id Z) (hu := mapsTo_id C) (hw := mapsTo_id ∅) (Square.isQuis_id _) hq
    (Square.isQuis_id _) (fun _ => rfl) (fun _ => rfl) P'' γ ζ).2 hζ
  refine h.assoc h₁ hB h₀ (fun _ => rfl) (fun _ => rfl) H ?_ hτ
  convert h₂ using 2 <;> exact (Orientation.map_eq_self _ rfl _).symm

end Parts

section Lines

variable {S : Type u} [TopologicalSpace S] {A : Set S} {P : Orient A} {α : Orient (∅ : Set A)}
  {σ : Orient (∅ : Set S)}

/-- The value of a product at bases that are adapted to the exact sequence of a pair. -/
theorem toPair_eq_of_part (hA : HasPart A)
    (hσ : IsProduct hA.extension (relRestrict ((ContinuousMap.id S).restrict A) hA.mapsTo_right)
      P.toLine α.toLine σ.toLine) {p q r u : ℕ} (b : AdaptedBases A p q r u)
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 1)) :
    σ.toPair.1 _ _ b.zero b.one =
      (-1) ^ (u * q) * P.toPair.1 _ _ b.relZero b.relOne * α.toPair.1 _ _ b.part w := by
  have hA' : hA.extension = relRestrict (.id S) (mapsTo_empty (ContinuousMap.id S) A) :=
    hA.extension_left
  refine Units.ext ((hσ.baseValue_eq hA.isShortExact (x := b.relZero.map (relH0Equiv A))
    (x' := b.relOne.map (relH1Equiv A)) (y := b.part.map (relH0Equiv ∅))
    (y' := w.map (relH1Equiv ∅)) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_)
      fun i => i.elim0).trans ?_)
  · rw [Basis.map_apply, Basis.map_apply, ← b.map_relZero, hA']
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← b.map_zero]
    exact (relH0Equiv_map _).symm
  · rw [Basis.map_apply, Basis.map_apply, ← b.connecting_part, hA']
    exact exists_connecting_part _
  · rw [Basis.map_apply, Basis.map_apply, hA']
    refine (Submodule.mkQ_surjective _ _).imp fun _ hn => ⟨hn, (relH1Equiv_map hn).trans ?_⟩
    exact congrArg _ (b.map_relOne i)
  · simp [Orientation.toPair_apply]

/-- The sign that the orders of the factors of `det (H⁰(S) ⊕ H⁰(A)) ⊗ (det H¹(S))⁻¹` and of
`det H⁰(S, A) ⊗ (det H¹(S, A))⁻¹ ⊗ det H⁰(A)` give. -/
def pairSign (A : Set S) : ℤˣ :=
  (-1) ^ (finrank ℤ (relativeCohomology ℤ S ℤ ∅ 1) *
    (finrank ℤ (relativeCohomology ℤ S ℤ ∅ 0) + finrank ℤ (relativeCohomology ℤ S ℤ A 0)))

theorem pairSign_eq {p q r u : ℕ} (b : AdaptedBases A p q r u) : pairSign A = (-1) ^ (u * q) := by
  rw [pairSign, finrank_eq_card_basis b.one, finrank_eq_card_basis b.zero,
    finrank_eq_card_basis b.relZero, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    show u * (p + q + p) = 2 * (u * p) + u * q by ring, pow_add, (even_two_mul _).neg_one_pow,
    one_mul]

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The coordinates of the element of the line of a pair that corresponds to a multiple of a power
of an orientation. -/
theorem apply_eq_of_isRelative (hA : HasPart A)
    (hσ : IsProduct hA.extension (relRestrict ((ContinuousMap.id S).restrict A) hA.mapsTo_right)
      P.toLine α.toLine σ.toLine) {s : surfaceLine K d A} {c : K}
    (hs : surfaceLine.IsRelative s (c • P.toPair.power K d)) {m n l : ℕ}
    (x₀ : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (x₁ : Basis (Fin n) ℤ (relativeCohomology ℤ S ℤ ∅ 1))
    (v : Basis (Fin l) ℤ (relativeCohomology ℤ A ℤ ∅ 0))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 1)) :
    s.1 _ _ ((x₀.prod v).reindex finSumFinEquiv) x₁ =
      (pairSign A * (σ.toPair.1 _ _ x₀ x₁ * α.toPair.1 _ _ v w)) ^ d • c := by
  obtain ⟨p, q, r, u, b, hb⟩ := surfaceLine.isRelative_iff.1 hs
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x₀.indexEquiv b.zero⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨x₁.indexEquiv b.one⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨v.indexEquiv b.part⟩
  have hb' : s.1 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) b.one =
      P.toPair.1 _ _ b.relZero b.relOne ^ d • c :=
    hb.trans ((mul_smul_comm _ _ _).trans (by rw [mul_one]))
  rw [s.2 _ _ ((b.zero.prod b.part).reindex finSumFinEquiv) _ b.one, unit_det_prod, hb', smul_smul,
    ← mul_zpow, σ.toPair.apply_eq b.zero x₀ b.one, α.toPair.apply_eq b.part v w w, unit_det_self,
    toPair_eq_of_part hA hσ b w, pairSign_eq b]
  congr 2
  refine (mul_one _).symm.trans ((congrArg (_ * ·) (Int.units_mul_self ((-1) ^ (n * q) *
    α.toPair.1 _ _ b.part w)).symm).trans ?_)
  rw [mul_one]
  ac_rfl

end Lines

section Glued

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)} {K : Type v} [CommRing K] {d : ℤ}

/-- The isomorphism `φ` of determinant lines is the power `d` of the one that the Mayer–Vietoris
sequence gives.  The coordinate of a product is the product of the coordinates, up to a sign that
depends on ranks, at all bases whose volume elements correspond under the determinant of the
sequence; the restriction from `C` to `B` takes the basis `b'` to `b`. -/
def IsMayerVietoris (h : IsPairGluing A B C f g) (h' : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g)
    (φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C) : Prop :=
  ∀ (p q r l m n a c : ℕ) (e : m + n = p + q)
    (z₀ : Basis (Fin p) ℤ (relativeCohomology ℤ Z ℤ ∅ 0))
    (z₁ : Basis (Fin (r + (a + c))) ℤ (relativeCohomology ℤ Z ℤ ∅ 1))
    (v : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0))
    (w : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 1))
    (x₀ : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ ∅ 0))
    (x₁ : Basis (Fin a) ℤ (relativeCohomology ℤ S ℤ ∅ 1))
    (y₀ : Basis (Fin n) ℤ (relativeCohomology ℤ T ℤ ∅ 0))
    (y₁ : Basis (Fin c) ℤ (relativeCohomology ℤ T ℤ ∅ 1))
    (b : Basis (Fin l) ℤ (relativeCohomology ℤ B ℤ ∅ 0))
    (b' : Basis (Fin l) ℤ (relativeCohomology ℤ C ℤ ∅ 0)),
    Corresponds (r := r) (t := a + c) (e := 0) (toPieces f g 0) (toPart (partMap h') 0)
      (fromPart h') (toPieces f g 1) (toPart (partMap h') 1) z₀
      ((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e))) v z₁
      ((x₁.prod y₁).reindex finSumFinEquiv) w →
    (∀ i, relativeCohomology.map ℤ ℤ 0 (restrictPair g h.mapsTo_right) (mapsTo_empty _ ∅) (b' i) =
      b i) →
    ∀ s s', (φ (s' ⊗ₜ s)).1 _ _ ((z₀.prod b').reindex finSumFinEquiv) z₁ =
      (pairSign A * pairSign B * pairSign C *
        (-1) ^ ((n + c) * (r + q) + (a + c) * q + a * (n + c))) ^ d •
          (s'.1 _ _ ((y₀.prod b).reindex finSumFinEquiv) y₁ *
            s.1 _ _ ((x₀.prod v).reindex finSumFinEquiv) x₁)

/-- The coordinates of multiples of powers of orientations at bases that correspond under the
Mayer–Vietoris sequence. -/
theorem apply_eq_of_corresponds (h : IsPairGluing A B C f g)
    (h' : IsPairGluing A (∅ : Set T) (∅ : Set Z) f g) (hC : C ⊆ range g) (hA : HasPart A)
    (hB : HasPart B) (hC' : HasPart C) [Subsingleton (relativeCohomology ℤ B ℤ ∅ 1)]
    [Subsingleton (relativeCohomology ℤ C ℤ ∅ 1)] {P : Orient A} {P' : Orient B} {P'' : Orient C}
    (H : IsProduct h.extension (relRestrict g h.mapsTo_right) P.toLine P'.toLine P''.toLine)
    {s : surfaceLine K d A} {s' : surfaceLine K d B} {s'' : surfaceLine K d C} {t t' : K}
    (hs : surfaceLine.IsRelative s (t • P.toPair.power K d))
    (hs' : surfaceLine.IsRelative s' (t' • P'.toPair.power K d))
    (hs'' : surfaceLine.IsRelative s'' ((t' * t) • P''.toPair.power K d)) {p q r l m n a c : ℕ}
    {z₀ : Basis (Fin p) ℤ (relativeCohomology ℤ Z ℤ ∅ 0)}
    {z₁ : Basis (Fin (r + (a + c))) ℤ (relativeCohomology ℤ Z ℤ ∅ 1)}
    {v : Basis (Fin (r + q)) ℤ (relativeCohomology ℤ A ℤ ∅ 0)}
    {w : Basis (Fin 0) ℤ (relativeCohomology ℤ A ℤ ∅ 1)}
    {x₀ : Basis (Fin m) ℤ (relativeCohomology ℤ S ℤ ∅ 0)}
    {x₁ : Basis (Fin a) ℤ (relativeCohomology ℤ S ℤ ∅ 1)}
    {y₀ : Basis (Fin n) ℤ (relativeCohomology ℤ T ℤ ∅ 0)}
    {y₁ : Basis (Fin c) ℤ (relativeCohomology ℤ T ℤ ∅ 1)} {e : m + n = p + q}
    (hb : Corresponds (t := a + c) (e := 0) (toPieces f g 0) (toPart (partMap h') 0) (fromPart h')
      (toPieces f g 1) (toPart (partMap h') 1) z₀
      ((x₀.prod y₀).reindex (finSumFinEquiv.trans (finCongr e))) v z₁
      ((x₁.prod y₁).reindex finSumFinEquiv) w) {b : Basis (Fin l) ℤ (relativeCohomology ℤ B ℤ ∅ 0)}
    {b' : Basis (Fin l) ℤ (relativeCohomology ℤ C ℤ ∅ 0)}
    (hb' : ∀ i, relativeCohomology.map ℤ ℤ 0 (restrictPair g h.mapsTo_right) (mapsTo_empty _ ∅)
      (b' i) = b i) :
    s''.1 _ _ ((z₀.prod b').reindex finSumFinEquiv) z₁ =
      (pairSign A * pairSign B * pairSign C *
        (-1) ^ ((n + c) * (r + q) + (a + c) * q + a * (n + c))) ^ d •
          (s'.1 _ _ ((y₀.prod b).reindex finSumFinEquiv) y₁ *
            s.1 _ _ ((x₀.prod v).reindex finSumFinEquiv) x₁) := by
  have hq : (relRestrict (restrictPair g h.mapsTo_right) (mapsTo_empty _ (∅ : Set C))).IsQuis :=
    isQuis_relRestrict (isOpenEmbedding_restrictPair h) (surjective_restrictPair h hC) fun _ => .rfl
  obtain ⟨α⟩ := Orientation.nonempty_of_res (basesRes v w)
  obtain ⟨γ⟩ := Orientation.nonempty_of_res (basesRes (n := 0) b' (.empty _))
  obtain ⟨σ, hσ⟩ := Orientation.exists_isProduct hA.isShortExact P α
  obtain ⟨τ, hτ⟩ := Orientation.exists_isProduct hB.isShortExact P' (γ.map hq)
  obtain ⟨ζ, hζ⟩ := Orientation.exists_isProduct hC'.isShortExact P'' γ
  have h₁ : ζ.toPair.1 _ _ z₀ z₁ * α.toPair.1 _ 0 v w =
      (-1) ^ ((n + c) * (r + q) + (a + c) * q + a * (n + c)) *
        (σ.toPair.1 _ _ x₀ x₁ * τ.toPair.1 _ _ y₀ y₁) :=
    toPair_mul_toPair (e₁ := rfl) hA h' (apply_partMap h') hσ
      (isProduct_of_subset h hC h' hB hC' hq H hτ hζ) hb
  have h₂ : (γ.map hq).toPair.1 _ 0 b (.empty _) = γ.toPair.1 _ 0 b' (.empty _) := by
    rw [← Orientation.pull_toPair (bijective_map_of_isQuis hq) hq γ]
    refine congrArg₂ (γ.toPair.1 _ _) (Basis.eq_of_apply_eq fun i => ?_)
      (Basis.eq_of_apply_eq fun i => i.elim0)
    rw [Basis.map_apply, LinearEquiv.symm_apply_eq]
    exact (hb' i).symm
  rw [apply_eq_of_isRelative hA hσ hs x₀ x₁ v w,
    apply_eq_of_isRelative hB hτ hs' y₀ y₁ b (.empty _),
    apply_eq_of_isRelative hC' hζ hs'' z₀ z₁ b' (.empty _), h₂, smul_mul_smul_comm, smul_smul,
    ← mul_zpow, ← mul_zpow]
  congr 2
  have h₃ := Int.units_mul_self (pairSign A * pairSign B * α.toPair.1 _ 0 v w)
  refine (mul_one _).symm.trans ((congrArg (_ * ·) h₃.symm).trans ?_)
  refine Eq.trans (b := pairSign A * pairSign B * pairSign C * γ.toPair.1 _ 0 b' (.empty _) *
    (pairSign A * pairSign B * α.toPair.1 _ 0 v w) *
      (ζ.toPair.1 _ _ z₀ z₁ * α.toPair.1 _ 0 v w)) (by ac_rfl) ?_
  rw [h₁]
  ac_rfl

end Glued

section Surfaces

variable {k n : ℕ} {T : Type} [TopologicalSpace T]
  {a : Fin k → C(ExtendedSimplex n × halfAnnulus, T)} {A : Set T}

theorem hasPart_collars (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    HasPart A := by
  have hr : range (collarMap a) = A := Set.ext fun q => Iff.trans
    ⟨fun ⟨x, hx⟩ => ⟨x.1, x.2, hx⟩, fun ⟨i, p, hp⟩ => ⟨⟨i, p⟩, hp⟩⟩ (hA q).symm
  refine isPairGluing_of_range_eq (isPairGluing_collarMap ha hne hA) ?_
    (hr.trans Subtype.range_coe.symm)
  exact (hr ▸ (isOpenEmbedding_collarMap ha hne).isOpen_range : IsOpen A).isOpenEmbedding_subtypeVal

theorem subsingleton_collars (ha : ∀ i, IsOpenEmbedding (a i))
    (hne : ∀ i j, i ≠ j → ∀ p q, a i p ≠ a j q) (hA : ∀ q, q ∈ A ↔ ∃ i p, a i p = q) :
    Subsingleton (relativeCohomology ℤ A ℤ ∅ 1) := by
  have h := isPairGluing_collarMap ha hne hA
  have hW : A = ∅ ∪ range (collarMap a) := Set.ext h.mem_left
  subst hW
  exact (bijective_map_of_isQuis (isQuis_of_bijective h.bijective_right₀ h.bijective_right₁) 1
    one_lt_two).1.subsingleton

theorem hasPart_outgoingPart {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    (X : OpenClosedFamily α β n) : HasPart X.outgoingPart :=
  hasPart_collars X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart

instance {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} (X : OpenClosedFamily α β n) :
    Subsingleton (relativeCohomology ℤ X.outgoingPart ℤ ∅ 1) :=
  subsingleton_collars X.isOpenEmbedding_outgoingMap X.outgoingMap_ne X.mem_outgoingPart

/-- The outgoing open boundaries of a composite lie in its later piece. -/
theorem outgoingPart_subset {L : Type u} {α β γ : OpenClosedBoundary L} {n : ℕ}
    {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n} {Z : OpenClosedFamily α γ n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsComposite X Y Z i j) :
    Z.outgoingPart ⊆ range (totalMap h.right.1.1) := by
  rintro ⟨b, z⟩ ⟨k, w, hw⟩
  exact ⟨(b, Y.outgoing _ b w), Prod.ext rfl ((h.outgoing _ b w).symm.trans hw)⟩

variable {L K : Type u} [CommRing K] {d : ℤ} {N : ℕ} {α β γ : OpenBoundary L}
  {X : OpenClosedFamily α.1 β.1 N} {Y : OpenClosedFamily β.1 γ.1 N} {Z : OpenClosedFamily α.1 γ.1 N}
  {i : ExtendedSimplex N → X.carrier → Z.carrier} {j : ExtendedSimplex N → Y.carrier → Z.carrier}

theorem isPairGluing_composite (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart (totalMap h.left.1.1)
      (totalMap h.right.1.1) :=
  (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing

/-- The total space of a composite consists of those of the pieces, and their common part are the
outgoing collars of the earlier piece. -/
theorem isPairGluing_part (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsPairGluing X.outgoingPart (∅ : Set (ExtendedSimplex N × Y.carrier))
      (∅ : Set (ExtendedSimplex N × Z.carrier)) (totalMap h.left.1.1) (totalMap h.right.1.1) :=
  isPairGluing_of_subset (isPairGluing_composite h) (outgoingPart_subset h) (hasPart_outgoingPart X)

variable (K d) in
/-- The isomorphism by which sections over composite surfaces are multiplied is the determinant of
the Mayer–Vietoris sequence. -/
theorem isMayerVietoris_composite (h : OpenClosedFamily.IsComposite X Y Z i j) :
    IsMayerVietoris (isPairGluing_composite h) (isPairGluing_part h) (h.lineEquiv K d) := by
  intro p q r l m n a c e z₀ z₁ v w x₀ x₁ y₀ y₁ b b' hb hb' s s'
  have h' := isPairGluing_composite h
  let P := (Orientation.nonempty_of_res X.nonempty_res.some).some
  let P' := (Orientation.nonempty_of_res Y.nonempty_res.some).some
  have H := Orientation.exists_isProduct h'.isShortExact P P'
  have ht := exists_eq_smul_power (X := X.toOpen) (X.relativeEquiv s) P.toPair
  have ht' := exists_eq_smul_power (X := Y.toOpen) (Y.relativeEquiv s') P'.toPair
  have ht'' := OpenClosedFamily.relativeEquiv_apply_tmul h'
    (h.existsUnique_isGluing K d).choose_spec.1 (h'.isGlued_toPair_iff.2 H.choose_spec)
      ht.choose_spec ht'.choose_spec
  exact apply_eq_of_corresponds h' (isPairGluing_part h) (outgoingPart_subset h)
    (hasPart_outgoingPart X) (hasPart_outgoingPart Y) (hasPart_outgoingPart Z) H.choose_spec
    (OpenClosedFamily.isRelative_iff.2 ht.choose_spec)
    (OpenClosedFamily.isRelative_iff.2 ht'.choose_spec) (OpenClosedFamily.isRelative_iff.2 ht'') hb
    hb'

end Surfaces

end RefinedNotions.DeterminantSequence

end
