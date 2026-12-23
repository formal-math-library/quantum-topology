/-
Composites and gluings of holomorphic symplectic varieties as symplectic quotients.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositePoints
import Canon.Lemmas.Supplements.Hamiltonian.SymplecticComposite
import Canon.Lemmas.Unicity.Density

/-!
# Composites as symplectic quotients

Let `X` and `Y` be holomorphic symplectic varieties with a common reductive middle group `G`.  Their
composites are the varieties whose points are the quotient by `G` of the set of the points `(x, y)`
of `X × Y` with `μ_X(x) + μ_Y(y) = 0`, with the bracket of functions, the other groups, their moment
maps and the scaling that come from `X × Y`.

## Main definitions

* `HamiltonianAlgebra.IsQuotientMap X Y Z q`: the map `q` is the symplectic quotient.

## Main results

* `HamiltonianAlgebra.isSymplecticComposite_iff_exists_isQuotientMap`: composites of morphisms.
* `HamiltonianAlgebra.isGluingAlong_iff_exists_isQuotientMap`: gluings along one factor of each.
-/

noncomputable section

open TensorProduct RightComodule Algebra.TensorProduct HamiltonianAction
open FurtherNotions.Hamiltonian Supplements.Hamiltonian

namespace HamiltonianAlgebra

/-- A function on an affine variety is in the radical of an ideal if it vanishes at the common zeros
of the ideal. -/
theorem mem_radical_of_forall_algHom {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {I : Ideal A} {z : A} (h : ∀ x : A →ₐ[ℂ] ℂ, (∀ a ∈ I, x a = 0) → x z = 0) : z ∈ I.radical := by
  by_contra hz
  have : IsReduced (A ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical I)
  obtain ⟨f, hf⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (Z := A ⧸ I.radical)
    (mt Ideal.Quotient.eq_zero_iff_mem.1 hz)
  exact hf (h (f.comp (Ideal.Quotient.mkₐ ℂ _)) fun a ha ↦
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical ha))).trans (map_zero f))

variable {G : ComplexAlgebraicGroup} {ι ν : Type} {a : ι → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {X : HamiltonianAlgebra (Sum.elim a fun _ : Unit ↦ G) True}
  {Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c) True}
  {Z : HamiltonianAlgebra (Sum.elim a c) True}

variable (X Y) in
/-- The pairs `(x, y)` of points with `μ_X(x) + μ_Y(y) = 0`. -/
abbrev zeroPairs : Set ((X.carrier →ₐ[ℂ] ℂ) × (Y.carrier →ₐ[ℂ] ℂ)) :=
  pairZeros (G := G) (X.action (.inr ())) (Y.action (.inl ()))

/-- The map `q` from the set of the pairs `(x, y)` with `μ_X(x) + μ_Y(y) = 0` to the points of `Z`
is the symplectic quotient by the middle group `G`. -/
structure IsQuotientMap (X : HamiltonianAlgebra (Sum.elim a fun _ : Unit ↦ G) True)
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) c) True)
    (Z : HamiltonianAlgebra (Sum.elim a c) True)
    (q : zeroPairs X Y → (Z.carrier →ₐ[ℂ] ℂ)) : Prop where
  /-- Every point of `Z` comes from a pair. -/
  surjective : Function.Surjective q
  /-- The functions on `Z` are those on `X × Y` that `G` fixes. -/
  function_iff : ∀ φ : zeroPairs X Y → ℂ, (∃ f, ∀ p, q p f = φ p) ↔
    ∃ F, (∀ g, diagonalAct X.underlying Y.underlying () g F = F) ∧
      ∀ p, productMap p.1.1 p.1.2 F = φ p
  /-- Their brackets are those on `X × Y`. -/
  bracket : ∀ F F' f f', (∀ g, diagonalAct X.underlying Y.underlying () g F = F) →
    (∀ g, diagonalAct X.underlying Y.underlying () g F' = F') →
    (∀ p, q p f = productMap p.1.1 p.1.2 F) → (∀ p, q p f' = productMap p.1.1 p.1.2 F') →
      ∀ p, q p (Z.poisson.bracket f f') =
        productMap p.1.1 p.1.2 ((X.poisson.tensorProduct Y.poisson).bracket F F')
  /-- The other groups of `X` act on `x`. -/
  act_left : ∀ i g p p', p'.1 = (p.1.1.comp ((X.action (.inl i)).act g), p.1.2) →
    q p' = (q p).comp ((Z.action (.inl i)).act g)
  /-- The other groups of `Y` act on `y`. -/
  act_right : ∀ i g p p', p'.1 = (p.1.1, p.1.2.comp ((Y.action (.inr i)).act g)) →
    q p' = (q p).comp ((Z.action (.inr i)).act g)
  /-- The moment maps of the other groups of `X` are those of `X`. -/
  comoment_left : ∀ i ξ p,
    q p ((Z.action (.inl i)).comoment ξ) = p.1.1 ((X.action (.inl i)).comoment ξ)
  /-- The moment maps of the other groups of `Y` are those of `Y`. -/
  comoment_right : ∀ i ξ p,
    q p ((Z.action (.inr i)).comoment ξ) = p.1.2 ((Y.action (.inr i)).comoment ξ)
  /-- The scaling is that of both factors. -/
  scaling : ∀ t p p', p'.1 = (p.1.1.comp ((X.scaling trivial).act t),
    p.1.2.comp ((Y.scaling trivial).act t)) → q p' = (q p).comp ((Z.scaling trivial).act t)

/-- The invariant functions and the ideal of the zero fibre. -/
theorem exists_invariantSubalgebra [Algebra.Smooth ℂ G.functions]
    {m : HamiltonianAction X.poisson G} (hm : m = X.action (.inr ()))
    {n : HamiltonianAction Y.poisson G} (hn : n = Y.action (.inl ())) :
    (∀ F, F ∈ (m.tensor n).isAlgebraCoaction.invariantSubalgebra ↔
      ∀ k g, diagonalAct X.underlying Y.underlying k g F = F) ∧
      momentIdeal X.underlying Y.underlying = (m.tensor n).zeroFibreIdeal := by
  refine ⟨fun F ↦ ?_, ?_⟩
  · have h : ∀ k g, diagonalAct X.underlying Y.underlying k g = (m.tensor n).act g := fun k g ↦ by
      rw [hm, hn]
      exact (HamiltonianAction.tensor_act _ _ g).symm
    simp only [h]
    exact ⟨fun hF _ g ↦ (m.tensor n).act_of_mem_invariants g hF,
      fun hF ↦ (m.tensor n).mem_invariants (hF ())⟩
  · rw [hm, hn]
    exact congrArg Ideal.span (Set.ext fun z ↦
      ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨ξ, hξ⟩ ↦ ⟨⟨(), ξ⟩, hξ⟩⟩)

/-- The value of a function at a pair moved by two maps. -/
theorem productMap_comp {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (x : A →ₐ[ℂ] ℂ) (y : B →ₐ[ℂ] ℂ) (u : A →ₐ[ℂ] A) (v : B →ₐ[ℂ] B) (F : A ⊗[ℂ] B) :
    productMap (x.comp u) (y.comp v) F = productMap x y (Algebra.TensorProduct.map u v F) :=
  DFunLike.congr_fun (Algebra.TensorProduct.ext' fun b b' ↦ by simp :
    productMap (x.comp u) (y.comp v) = (productMap x y).comp (Algebra.TensorProduct.map u v)) F

/-- A composite over a reductive group is the symplectic quotient. -/
theorem IsSymplecticComposite.exists_isQuotientMap
    (hG : HopfAlgebra.IsReductive ℂ G.functions) (h : IsSymplecticComposite X Y Z) :
    ∃ q, IsQuotientMap X Y Z q := by
  have hX := (X.isSymplectic trivial).finiteType
  have hY := (Y.isSymplectic trivial).finiteType
  have hZ := (Z.isSymplectic trivial).finiteType
  have hZ' := (Z.isSymplectic trivial).isReduced
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  have := hG.1
  have : Nontrivial G.functions :=
    (Bialgebra.counitAlgHom ℂ G.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hG.hasStableComplements
  let m : HamiltonianAction X.poisson G := X.action (.inr ())
  let n : HamiltonianAction Y.poisson G := Y.action (.inl ())
  let S := (m.tensor n).isAlgebraCoaction.invariantSubalgebra
  obtain ⟨hS, hI⟩ := exists_invariantSubalgebra (X := X) (Y := Y) (m := m) rfl (n := n) rfl
  obtain ⟨π, hπ, hs⟩ := (isSymplecticComposite_iff_fixed (b := fun _ : Unit ↦ G) (μ := fun _ ↦ μ)
    (fun _ ↦ hμ) (S := S) hS).1 h
  obtain ⟨q, hq, hqπ, -⟩ := HamiltonianAction.exists_pointQuotient m n hμ hπ.surjective
    (fun s hs ↦ (hπ.eq_zero_iff s).2 (Ideal.le_radical (hI ▸ hs)))
    fun s hs ↦ hI ▸ (hπ.eq_zero_iff s).1 hs
  obtain ⟨-, -, -, hl, hr, hml, hmr⟩ := isSubquotient_outer_iff.1 hπ
  have huniq : ∀ f (s : S), (∀ p, q p f = productMap p.1.1 p.1.2 s.1) → f = π s := fun f s h ↦ by
    by_contra hne
    obtain ⟨w, hw⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (sub_ne_zero.2 hne)
    obtain ⟨p, rfl⟩ := hq w
    exact hw (by rw [map_sub, h, hqπ, sub_self])
  have hmem : ∀ F, (∀ g, diagonalAct X.underlying Y.underlying () g F = F) → F ∈ S :=
    fun F hF ↦ (hS F).2 fun _ ↦ hF
  refine ⟨q, ⟨hq, fun φ ↦ ⟨fun ⟨f, h⟩ ↦ ?_, fun ⟨F, hF, h⟩ ↦ ?_⟩,
    fun F F' f f' hF hF' h h' p ↦ ?_, fun i g p p' h ↦ AlgHom.ext fun f ↦ ?_,
    fun i g p p' h ↦ AlgHom.ext fun f ↦ ?_, fun i ξ p ↦ ?_, fun i ξ p ↦ ?_,
    fun t p p' h ↦ AlgHom.ext fun f ↦ ?_⟩⟩
  · obtain ⟨s, rfl⟩ := hπ.surjective f
    exact ⟨s.1, (hS _).1 s.2 (), fun p ↦ (hqπ p s).symm.trans (h p)⟩
  · exact ⟨π ⟨F, hmem F hF⟩, fun p ↦ (hqπ p _).trans (h p)⟩
  · obtain ⟨r, hr, hr'⟩ := hπ.bracket ⟨F, hmem F hF⟩ ⟨F', hmem F' hF'⟩ (hmem F hF) (hmem F' hF')
    rw [huniq f ⟨F, _⟩ h, huniq f' ⟨F', _⟩ h']
    exact (congrArg (q p) hr'.symm).trans ((hqπ p r).trans (congrArg _ hr))
  · obtain ⟨s, rfl⟩ := hπ.surjective f
    obtain ⟨r, hr, hr'⟩ := hl i g s
    rw [hqπ, h]
    exact ((productMap_comp _ _ _ _ _).trans (congrArg _ hr.symm)).trans
      ((congrArg (q p) hr'.symm).trans (hqπ p r)).symm
  · obtain ⟨s, rfl⟩ := hπ.surjective f
    obtain ⟨r, hr, hr'⟩ := hr i g s
    rw [hqπ, h]
    exact ((productMap_comp _ _ _ _ _).trans (congrArg _ hr.symm)).trans
      ((congrArg (q p) hr'.symm).trans (hqπ p r)).symm
  · obtain ⟨r, hr, hr'⟩ := hml i ξ
    refine (congrArg (q p) hr'.symm).trans ((hqπ p r).trans ((congrArg _ hr).trans ?_))
    exact (productMap_apply_tmul _ _ _ _).trans (by rw [map_one, mul_one])
  · obtain ⟨r, hr, hr'⟩ := hmr i ξ
    refine (congrArg (q p) hr'.symm).trans ((hqπ p r).trans ((congrArg _ hr).trans ?_))
    exact (productMap_apply_tmul _ _ _ _).trans (by rw [map_one, one_mul])
  · obtain ⟨s, rfl⟩ := hπ.surjective f
    obtain ⟨r, hr, hr'⟩ := hs trivial t s
    rw [hqπ, h, productMap_comp, ← hr]
    exact ((congrArg (q p) hr'.symm).trans (hqπ p r)).symm

/-- Functions on a set of points that come from an algebra give a map to it. -/
theorem exists_algHom_of_points {A C ι : Type} [CommRing A] [Algebra ℂ A] [CommRing C] [Algebra ℂ C]
    (S : Subalgebra ℂ A) {v : ι → (A →ₐ[ℂ] ℂ)} {q : ι → (C →ₐ[ℂ] ℂ)}
    (hq : ∀ f f', (∀ p, q p f = q p f') → f = f') (h : ∀ s ∈ S, ∃ f, ∀ p, q p f = v p s) :
    ∃ π : S →ₐ[ℂ] C, ∀ s p, q p (π s) = v p s.1 := by
  have h' : ∀ s : S, ∃ f, ∀ p, q p f = v p s.1 := fun s ↦ h s.1 s.2
  choose σ hσ using h'
  exact ⟨
    { toFun := σ
      map_one' := hq _ _ fun p ↦ (hσ 1 p).trans ((map_one _).trans (map_one _).symm)
      map_mul' := fun s s' ↦ hq _ _ fun p ↦ by
        rw [map_mul, hσ, hσ, hσ]
        exact map_mul _ _ _
      map_zero' := hq _ _ fun p ↦ (hσ 0 p).trans ((map_zero _).trans (map_zero _).symm)
      map_add' := fun s s' ↦ hq _ _ fun p ↦ by
        rw [map_add, hσ, hσ, hσ]
        exact map_add _ _ _
      commutes' := fun r ↦ hq _ _ fun p ↦
        (hσ _ p).trans ((AlgHom.commutes _ r).trans (AlgHom.commutes _ r).symm) }, hσ⟩

/-- The pairs where the moment maps have sum zero are the zeros of the moment ideal. -/
theorem mem_zeroPairs_iff {x : X.carrier →ₐ[ℂ] ℂ} {y : Y.carrier →ₐ[ℂ] ℂ} :
    (x, y) ∈ zeroPairs X Y ↔
      momentIdeal X.underlying Y.underlying ≤ RingHom.ker (productMap x y) := by
  have h : ∀ ξ, productMap x y ((X.action (.inr ())).comoment ξ ⊗ₜ[ℂ] 1 +
      1 ⊗ₜ[ℂ] (Y.action (.inl ())).comoment ξ) = x ((X.action (.inr ())).comoment ξ) +
        y ((Y.action (.inl ())).comoment ξ) := fun ξ ↦ by simp
  refine Iff.trans ?_ Ideal.span_le.symm
  refine ⟨?_, fun hxy ξ ↦ (h ξ).symm.trans (hxy ⟨⟨(), ξ⟩, rfl⟩)⟩
  rintro hxy _ ⟨⟨⟨⟩, ξ⟩, rfl⟩
  exact (h ξ).trans (hxy ξ)

/-- The functions in the radical of the moment ideal are those that vanish where the moment maps
have sum zero. -/
theorem mem_radical_momentIdeal_iff [Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier)]
    {F : X.carrier ⊗[ℂ] Y.carrier} : F ∈ (momentIdeal X.underlying Y.underlying).radical ↔
      ∀ p ∈ zeroPairs X Y, productMap p.1 p.2 F = 0 := by
  refine ⟨fun hF p hp ↦ (RingHom.ker_isPrime (productMap p.1 p.2)).radical_le_iff.2
    (mem_zeroPairs_iff.1 hp) hF, fun h ↦ mem_radical_of_forall_algHom fun x hx ↦ ?_⟩
  have hx' : productMap (x.comp includeLeft) (x.comp includeRight) = x :=
    Algebra.TensorProduct.ext' fun b b' ↦ by
      rw [productMap_apply_tmul, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul]
      simp
  exact (DFunLike.congr_fun hx' F).symm.trans (h (x.comp includeLeft, x.comp includeRight)
    (mem_zeroPairs_iff.2 fun F hF ↦ (DFunLike.congr_fun hx' F).trans (hx F hF)))

/-- Moving a pair of points with `μ_X(x) + μ_Y(y) = 0` by another group of `X` gives such a pair. -/
theorem comp_act_left_mem_zeroPairs (i : ι) (g : (a i).Point)
    (p : zeroPairs X Y) :
    (p.1.1.comp ((X.action (.inl i)).act g), p.1.2) ∈ zeroPairs X Y := fun ξ ↦
  (congrArg (· + p.1.2 ((Y.action (.inl ())).comoment ξ))
    (congrArg p.1.1 (X.act_comoment (.inl i) (.inr ()) (by simp) g ξ))).trans (p.2 ξ)

/-- Moving a pair of points with `μ_X(x) + μ_Y(y) = 0` by another group of `Y` gives such a pair. -/
theorem comp_act_right_mem_zeroPairs (i : ν) (g : (c i).Point)
    (p : zeroPairs X Y) :
    (p.1.1, p.1.2.comp ((Y.action (.inr i)).act g)) ∈ zeroPairs X Y := fun ξ ↦
  (congrArg (p.1.1 ((X.action (.inr ())).comoment ξ) + ·)
    (congrArg p.1.2 (Y.act_comoment (.inr i) (.inl ()) (by simp) g ξ))).trans (p.2 ξ)

/-- Moving a pair of points with `μ_X(x) + μ_Y(y) = 0` by the scalings gives such a pair. -/
theorem comp_scaling_mem_zeroPairs (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (p : zeroPairs X Y) :
    (p.1.1.comp ((X.scaling trivial).act t), p.1.2.comp ((Y.scaling trivial).act t)) ∈
      zeroPairs X Y := fun ξ ↦ by
  have h := p.2 ξ
  refine (congrArg₂ (· + ·) (congrArg p.1.1 (X.scale_comoment trivial (.inr ()) t ξ))
    (congrArg p.1.2 (Y.scale_comoment trivial (.inl ()) t ξ))).trans ?_
  rw [map_smul, map_smul, ← smul_add]
  exact (congrArg _ h).trans (smul_zero _)

/-- The other groups of `X` keep the functions that the middle group fixes. -/
theorem diagonalAct_map_left {F : X.carrier ⊗[ℂ] Y.carrier}
    (hF : ∀ k h, diagonalAct X.underlying Y.underlying k h F = F) (i : ι) (g : (a i).Point) :
    ∀ k h, diagonalAct X.underlying Y.underlying k h (Algebra.TensorProduct.map
      ((X.action (.inl i)).act g) (AlgHom.id ℂ Y.carrier) F) =
        Algebra.TensorProduct.map ((X.action (.inl i)).act g) (AlgHom.id ℂ Y.carrier) F :=
  fun k h ↦ (map_map_comm (f := (X.action (.inr k)).act h) (f' := (X.action (.inl i)).act g)
    (g := (Y.action (.inl k)).act h) (g' := AlgHom.id ℂ Y.carrier)
    (X.act_comm (.inr k) (.inl i) (by simp) h g) (fun _ ↦ rfl) F).trans (congrArg _ (hF k h))

/-- The other groups of `Y` keep the functions that the middle group fixes. -/
theorem diagonalAct_map_right {F : X.carrier ⊗[ℂ] Y.carrier}
    (hF : ∀ k h, diagonalAct X.underlying Y.underlying k h F = F) (i : ν) (g : (c i).Point) :
    ∀ k h, diagonalAct X.underlying Y.underlying k h (Algebra.TensorProduct.map
      (AlgHom.id ℂ X.carrier) ((Y.action (.inr i)).act g) F) =
        Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action (.inr i)).act g) F :=
  fun k h ↦ (map_map_comm (f := (X.action (.inr k)).act h) (f' := AlgHom.id ℂ X.carrier)
    (g := (Y.action (.inl k)).act h) (g' := (Y.action (.inr i)).act g) (fun _ ↦ rfl)
    (Y.act_comm (.inl k) (.inr i) (by simp) h g) F).trans (congrArg _ (hF k h))

/-- The scalings keep the functions that the middle group fixes. -/
theorem diagonalAct_map_scaling_eq {F : X.carrier ⊗[ℂ] Y.carrier}
    (hF : ∀ k h, diagonalAct X.underlying Y.underlying k h F = F)
    (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    ∀ k h, diagonalAct X.underlying Y.underlying k h (Algebra.TensorProduct.map
      ((X.scaling trivial).act t) ((Y.scaling trivial).act t) F) =
        Algebra.TensorProduct.map ((X.scaling trivial).act t) ((Y.scaling trivial).act t) F :=
  fun k h ↦ (diagonalAct_map_scaling (X := X) (Y := Y) trivial t k h F).trans
    (congrArg _ (hF k h))

/-- The other groups of `X` act on the functions on the quotient as on those on `X × Y`. -/
theorem IsQuotientMap.apply_act_left {q : zeroPairs X Y → (Z.carrier →ₐ[ℂ] ℂ)}
    (hq : IsQuotientMap X Y Z q) {f : Z.carrier} {F : X.carrier ⊗[ℂ] Y.carrier}
    (h : ∀ p, q p f = productMap p.1.1 p.1.2 F) (i : ι) (g : (a i).Point) (p : zeroPairs X Y) :
    productMap p.1.1 p.1.2 (Algebra.TensorProduct.map ((X.action (.inl i)).act g)
      (AlgHom.id ℂ Y.carrier) F) = q p ((Z.action (.inl i)).act g f) := by
  have h' := h ⟨_, comp_act_left_mem_zeroPairs i g p⟩
  rw [hq.act_left i g p _ rfl, AlgHom.comp_apply] at h'
  rw [h', ← productMap_comp, AlgHom.comp_id]

/-- The other groups of `Y` act on the functions on the quotient as on those on `X × Y`. -/
theorem IsQuotientMap.apply_act_right {q : zeroPairs X Y → (Z.carrier →ₐ[ℂ] ℂ)}
    (hq : IsQuotientMap X Y Z q) {f : Z.carrier} {F : X.carrier ⊗[ℂ] Y.carrier}
    (h : ∀ p, q p f = productMap p.1.1 p.1.2 F) (i : ν) (g : (c i).Point) (p : zeroPairs X Y) :
    productMap p.1.1 p.1.2 (Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier)
      ((Y.action (.inr i)).act g) F) = q p ((Z.action (.inr i)).act g f) := by
  have h' := h ⟨_, comp_act_right_mem_zeroPairs i g p⟩
  rw [hq.act_right i g p _ rfl, AlgHom.comp_apply] at h'
  rw [h', ← productMap_comp, AlgHom.comp_id]

/-- The scaling of the functions on the quotient is that of the functions on `X × Y`. -/
theorem IsQuotientMap.apply_scaling {q : zeroPairs X Y → (Z.carrier →ₐ[ℂ] ℂ)}
    (hq : IsQuotientMap X Y Z q) {f : Z.carrier} {F : X.carrier ⊗[ℂ] Y.carrier}
    (h : ∀ p, q p f = productMap p.1.1 p.1.2 F) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (p : zeroPairs X Y) : productMap p.1.1 p.1.2 (Algebra.TensorProduct.map
      ((X.scaling trivial).act t) ((Y.scaling trivial).act t) F) =
        q p ((Z.scaling trivial).act t f) :=
  ((productMap_comp p.1.1 p.1.2 _ _ F).symm.trans
    (h ⟨_, comp_scaling_mem_zeroPairs t p⟩).symm).trans
      (DFunLike.congr_fun (hq.scaling t p _ rfl) f)

/-- A symplectic quotient by a reductive group is a composite. -/
theorem IsQuotientMap.isSymplecticComposite (hG : HopfAlgebra.IsReductive ℂ G.functions)
    {q : zeroPairs X Y → (Z.carrier →ₐ[ℂ] ℂ)} (hq : IsQuotientMap X Y Z q) :
    IsSymplecticComposite X Y Z := by
  have hX := (X.isSymplectic trivial).finiteType
  have hY := (Y.isSymplectic trivial).finiteType
  have hZ := (Z.isSymplectic trivial).finiteType
  have hZ' := (Z.isSymplectic trivial).isReduced
  have : Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance
  have := hG.1
  have : Nontrivial G.functions :=
    (Bialgebra.counitAlgHom ℂ G.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hG.hasStableComplements
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier), ∀ F, F ∈ S ↔
      ∀ k g, diagonalAct X.underlying Y.underlying k g F = F :=
    ⟨invariantsModulo X.underlying Y.underlying ⊥, fun F ↦ mem_invariantsModulo_bot⟩
  have huniq : ∀ f f', (∀ p, q p f = q p f') → f = f' := fun f f' h ↦ by
    by_contra hne
    obtain ⟨w, hw⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (sub_ne_zero.2 hne)
    obtain ⟨p, rfl⟩ := hq.surjective w
    exact hw (by rw [map_sub, h, sub_self])
  obtain ⟨π, hπ⟩ := exists_algHom_of_points S (v := fun p : zeroPairs X Y ↦ productMap p.1.1 p.1.2)
    huniq fun s hs ↦ (hq.function_iff _).2 ⟨s, (hS _).1 hs (), fun _ ↦ rfl⟩
  refine (isSymplecticComposite_iff_fixed (X := X) (Y := Y) (Z := Z) (μ := fun _ ↦ μ) (fun _ ↦ hμ)
    (S := S) hS).2 ⟨π, isSubquotient_outer_iff.2 ⟨fun f ↦ ?_, fun s ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
      fun z w hz hw ↦ ?_, fun i g z ↦ ?_, fun i g z ↦ ?_, fun i ξ ↦ ?_, fun i ξ ↦ ?_⟩,
      fun h t z ↦ ?_⟩
  · obtain ⟨F, hF, h⟩ := (hq.function_iff fun p ↦ q p f).1 ⟨f, fun _ ↦ rfl⟩
    exact ⟨⟨F, (hS F).2 fun _ ↦ hF⟩, (hS F).2 fun _ ↦ hF, huniq _ _ fun p ↦ (hπ _ p).trans (h p)⟩
  · exact mem_radical_momentIdeal_iff.2 fun p hp ↦
      (hπ s ⟨p, hp⟩).symm.trans ((congrArg _ h).trans (map_zero _))
  · exact huniq _ _ fun p ↦
      (hπ s p).trans ((mem_radical_momentIdeal_iff.1 h p.1 p.2).trans (map_zero _).symm)
  · have h : ∀ g, diagonalAct X.underlying Y.underlying () g
        ((X.poisson.tensorProduct Y.poisson).bracket z.1 w.1) =
          (X.poisson.tensorProduct Y.poisson).bracket z.1 w.1 := fun g ↦
      diagonalAct_bracket ((hS z.1).1 hz () g) ((hS w.1).1 hw () g)
    exact ⟨⟨_, (hS _).2 fun _ ↦ h⟩, rfl, huniq _ _ fun p ↦ (hπ _ p).trans
      (hq.bracket z.1 w.1 _ _ ((hS _).1 hz ()) ((hS _).1 hw ()) (hπ z) (hπ w) p).symm⟩
  · exact ⟨⟨_, (hS _).2 (diagonalAct_map_left ((hS _).1 z.2) i g)⟩, rfl,
      huniq _ _ fun p ↦ (hπ _ p).trans (hq.apply_act_left (hπ z) i g p)⟩
  · exact ⟨⟨_, (hS _).2 (diagonalAct_map_right ((hS _).1 z.2) i g)⟩, rfl,
      huniq _ _ fun p ↦ (hπ _ p).trans (hq.apply_act_right (hπ z) i g p)⟩
  · exact ⟨⟨_, (hS _).2 (diagonalAct_outer_comoment (X := X.underlying) (Y := Y.underlying)
      (.inl i) ξ)⟩, rfl, huniq _ _ fun p ↦ (hπ _ p).trans (Eq.trans
        ((productMap_apply_tmul _ _ _ _).trans (by rw [map_one, mul_one]))
          (hq.comoment_left i ξ p).symm)⟩
  · exact ⟨⟨_, (hS _).2 (diagonalAct_outer_comoment (X := X.underlying) (Y := Y.underlying)
      (.inr i) ξ)⟩, rfl, huniq _ _ fun p ↦ (hπ _ p).trans (Eq.trans
        ((productMap_apply_tmul _ _ _ _).trans (by rw [map_one, one_mul]))
          (hq.comoment_right i ξ p).symm)⟩
  · exact ⟨⟨_, (hS _).2 (diagonalAct_map_scaling_eq ((hS _).1 z.2) t)⟩, rfl,
      huniq _ _ fun p ↦ (hπ _ p).trans (hq.apply_scaling (hπ z) t p)⟩

/-- **Composites are symplectic quotients.**  Over a reductive middle group the composites
(`HamiltonianAlgebra.IsSymplecticComposite`) of `X` and `Y` are the `Z` whose points are the
quotient by this group of the set of the pairs `(x, y)` with `μ_X(x) + μ_Y(y) = 0`. -/
theorem isSymplecticComposite_iff_exists_isQuotientMap
    (hG : HopfAlgebra.IsReductive ℂ G.functions) :
    IsSymplecticComposite X Y Z ↔ ∃ q, IsQuotientMap X Y Z q :=
  ⟨fun h ↦ h.exists_isQuotientMap hG, fun ⟨_, hq⟩ ↦ hq.isSymplecticComposite hG⟩

/-- **Gluings are symplectic quotients.**  The gluings (`HamiltonianAlgebra.IsGluingAlong`) of `X`
and `Y` along one copy of a reductive group `G` in each are the `Z` whose points are the quotient by
the diagonal `G` of the set of the pairs `(x, y)` with `μ_X(x) + μ_Y(y) = 0`. -/
theorem isGluingAlong_iff_exists_isQuotientMap (hG : HopfAlgebra.IsReductive ℂ G.functions)
    {α β γ : Type} {X : HamiltonianAlgebra (fun _ : α ↦ G) True}
    {Y : HamiltonianAlgebra (fun _ : β ↦ G) True} {Z : HamiltonianAlgebra (fun _ : γ ↦ G) True}
    {i : α} {j : β} {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ} :
    X.IsGluingAlong Y Z i j e ↔
      ∃ q : pairZeros (X.action i) (Y.action j) → (Z.carrier →ₐ[ℂ] ℂ),
        IsQuotientMap (X.reindex (factorLast i)).split
          (Y.reindex ((Equiv.sumComm _ _).trans (factorLast j))).split (Z.reindex e).split q :=
  Supplements.isGluingAlong_symplectic_iff.trans
    (isSymplecticComposite_iff_exists_isQuotientMap hG)

end HamiltonianAlgebra

end
