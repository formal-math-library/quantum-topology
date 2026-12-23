/-
The step class of a real function, and the value of a product of two step cocycles on a square.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.TorusCup
import Canon.Lemmas.RelativeCohomology.Basic.Basic

/-!
# Step classes

Let `f` be a continuous real function on a space `X` and `S` a subset of `X` on which `f` has no
zero.  The `0`-cochain with value `1` where `f` is positive and `0` elsewhere is constant along
every path of `S`, so its coboundary is a relative cocycle of `(X, S)`.  Its class in
`H^1(X, S; R)` is the step class of `f`; for `X = ℝ`, `f` the identity and `S` the complement of
the origin it is the class with value `1` on the paths from negative to positive numbers.

The plane, with the two coordinate functions, gives two step cocycles.  Their cup product takes
the value `1` on the square with vertices `(±1, ±1)`, cut along its diagonal into two triangles,
and the product in the other order takes the value `-1`.

## Main definitions and results

* `AlgebraicTopology.stepCochain`, `AlgebraicTopology.relativeCohomology.stepClass`: the step
  cochain and the step class.
* `AlgebraicTopology.relativeCohomology.evalPath_stepClass`,
  `AlgebraicTopology.relativeCohomology.map_stepClass`: the values of the step class on paths, and
  its pull-backs.
* `AlgebraicTopology.squareChain`: the square as a singular `2`-chain.
* `AlgebraicTopology.singularChainBoundary_squareChain_mem`: its boundary is the sum of a chain
  on which the first coordinate has no zero and a chain on which the second one has none.
* `AlgebraicTopology.linearCombination_cochainCup_stepCochain_squareChain`,
  `AlgebraicTopology.linearCombination_cochainCup_stepCochain_squareChain_swap`: the values `1`
  and `-1` of the two products.
-/

universe u w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The **step cochain** of a real function `f` on `X`: the singular `0`-cochain with value `1`
at the points where `f` is positive and `0` at the other points. -/
noncomputable def stepCochain (f : X → ℝ) : singularCochain X R 0 :=
  functionCochain R fun x => if 0 < f x then 1 else 0

/-- The value of the step cochain at a point. -/
theorem stepCochain_vertexAt (f : X → ℝ) (x : X) :
    stepCochain R f (SingularSimplex.vertexAt x) = if 0 < f x then 1 else 0 :=
  functionCochain_vertexAt _ x

/-- The pull-back of a step cochain is the step cochain of the composed function. -/
theorem singularCochainMap_stepCochain (h : C(X, Y)) (f : Y → ℝ) :
    singularCochainMap R R 0 h (stepCochain R f) = stepCochain R (f ∘ h) :=
  singularCochainMap_functionCochain R h _

/-- A continuous real function without zero along a path is positive at both ends or at
neither. -/
theorem pos_iff_pos_of_path {f : X → ℝ} (hf : Continuous f) {x y : X} (γ : Path x y)
    (h : ∀ t, f (γ t) ≠ 0) : 0 < f x ↔ 0 < f y := by
  have hc : Continuous fun t : unitInterval => f (γ t) := hf.comp γ.continuous
  have key : ∀ s t : unitInterval, 0 < f (γ s) → 0 < f (γ t) := by
    intro s t hs
    by_contra ht
    obtain ⟨r, hr⟩ := intermediate_value_univ t s hc ⟨not_lt.1 ht, hs.le⟩
    exact h r hr
  constructor
  · intro hx
    have := key 0 1 (by simpa using hx)
    simpa using this
  · intro hy
    have := key 1 0 (by simpa using hy)
    simpa using this

/-- The coboundary of the step cochain of a continuous function takes, on the simplex of a path
along which the function has no zero, the value zero. -/
theorem singularCoboundary_stepCochain_ofPath_eq_zero {f : X → ℝ} (hf : Continuous f) {x y : X}
    (γ : Path x y) (h : ∀ t, f (γ t) ≠ 0) :
    singularCoboundary R X R 0 (stepCochain R f) (SingularSimplex.ofPath γ) = 0 := by
  rw [singularCoboundary_zero_ofPath, stepCochain_vertexAt, stepCochain_vertexAt,
    if_congr (pos_iff_pos_of_path hf γ h) rfl rfl, sub_self]

/-- The coboundary of the step cochain of a continuous function is a relative cocycle of every
pair `(X, S)` with `S` a subset on which the function has no zero. -/
theorem singularCoboundary_stepCochain_mem {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (hS : ∀ x ∈ S, f x ≠ 0) :
    singularCoboundary R X R 0 (stepCochain R f) ∈ relativeCocycles R X R S 1 := by
  refine mem_relativeCocycles_iff.2
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, singularCoboundary_sq_apply R X R 0 _⟩
  rw [← SingularSimplex.ofPath_edgePath σ]
  exact singularCoboundary_stepCochain_ofPath_eq_zero R hf _ fun t => hS _ (hσ _)

namespace relativeCohomology

/-- The **step class** of a continuous real function `f` on `X` in `H^1(X, S; R)`, for a subset
`S` on which `f` has no zero: the class of the coboundary of the `0`-cochain with value `1`
where `f` is positive and `0` elsewhere. -/
noncomputable def stepClass {f : X → ℝ} (hf : Continuous f) {S : Set X}
    (hS : ∀ x ∈ S, f x ≠ 0) : relativeCohomology R X R S 1 :=
  Submodule.Quotient.mk ⟨_, singularCoboundary_stepCochain_mem R hf hS⟩

/-- The value of the step class of `f` on a path from a point `x` of `S` to a point `y` of `S`:
`1` if the path goes from `f ≤ 0` to `f > 0`, `-1` in the opposite case, `0` otherwise. -/
theorem evalPath_stepClass {f : X → ℝ} (hf : Continuous f) {S : Set X} (hS : ∀ x ∈ S, f x ≠ 0)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) :
    evalPath R R S hx hy γ (stepClass R hf hS) =
      (if 0 < f y then 1 else 0) - if 0 < f x then 1 else 0 := by
  rw [stepClass, evalPath_mk]
  change singularCoboundary R X R 0 (stepCochain R f) (SingularSimplex.ofPath γ) = _
  rw [singularCoboundary_zero_ofPath, stepCochain_vertexAt, stepCochain_vertexAt]

/-- The pull-back of the step class of a function along a map of pairs is the step class of the
composed function. -/
theorem map_stepClass {S : Set X} {T : Set Y} (h : C(X, Y)) (hST : Set.MapsTo h S T) {f : Y → ℝ}
    (hf : Continuous f) (hT : ∀ y ∈ T, f y ≠ 0) (hfh : Continuous (f ∘ h))
    (hS : ∀ x ∈ S, (f ∘ h) x ≠ 0) :
    map R R 1 h hST (stepClass R hf hT) = stepClass R hfh hS := by
  rw [stepClass, map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R R 1 h (singularCoboundary R Y R 0 (stepCochain R f)) =
    singularCoboundary R X R 0 (stepCochain R (f ∘ h))
  rw [singularCochainMap_singularCoboundary, singularCochainMap_stepCochain]

end relativeCohomology

/-! ### The square -/

/-- The value of a step cochain at a point read through `g`. -/
theorem stepCochain_point (f : X → ℝ) (g : C(ℝ × ℝ, X)) (P : ℝ × ℝ) :
    stepCochain R f (SingularSimplex.point g P) = if 0 < f (g P) then 1 else 0 := by
  have h : SingularSimplex.point g P = SingularSimplex.vertexAt (g P) := by
    refine SingularSimplex.ext_toMap fun z => ?_
    rw [SingularSimplex.point, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
      SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    change g (SingularSimplex.affine ![P] z) = g P
    simp [SingularSimplex.affine_apply]
  rw [h, stepCochain_vertexAt]

/-- The value of the coboundary of a step cochain on a segment read through `g`. -/
theorem singularCoboundary_stepCochain_seg (f : X → ℝ) (g : C(ℝ × ℝ, X)) (P Q : ℝ × ℝ) :
    singularCoboundary R X R 0 (stepCochain R f) (SingularSimplex.seg g P Q) =
      (if 0 < f (g Q) then 1 else 0) - if 0 < f (g P) then 1 else 0 := by
  rw [singularCoboundary_zero_apply, SingularSimplex.δ_zero_seg, SingularSimplex.δ_one_seg,
    stepCochain_point, stepCochain_point]

/-- The value of the product of the coboundaries of two step cochains on a triangle read
through `g`. -/
theorem cochainCup_stepCochain_tri (f₁ f₂ : X → ℝ) (g : C(ℝ × ℝ, X)) (P₀ P₁ P₂ : ℝ × ℝ) :
    cochainCup (LinearMap.mul R R) 1 1 (singularCoboundary R X R 0 (stepCochain R f₁))
        (singularCoboundary R X R 0 (stepCochain R f₂)) (SingularSimplex.tri g P₀ P₁ P₂) =
      ((if 0 < f₁ (g P₁) then 1 else 0) - if 0 < f₁ (g P₀) then 1 else 0) *
        ((if 0 < f₂ (g P₂) then 1 else 0) - if 0 < f₂ (g P₁) then 1 else 0) := by
  rw [TorusCup.cochainCup_one_one_apply, SingularSimplex.δ_two_tri, SingularSimplex.δ_zero_tri,
    singularCoboundary_stepCochain_seg, singularCoboundary_stepCochain_seg]
  rfl

/-- The identity of the line has no zero in the complement of the origin. -/
theorem id_ne_zero_of_mem_compl_zero : ∀ x ∈ ({0}ᶜ : Set ℝ), id x ≠ 0 := fun _ h => h

/-- The first coordinate has no zero in the complement of the vertical axis of the plane. -/
theorem fst_ne_zero_of_mem_preimage :
    ∀ p ∈ (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)), p.1 ≠ 0 := fun _ h => h

/-- The second coordinate has no zero in the complement of the horizontal axis of the plane. -/
theorem snd_ne_zero_of_mem_preimage :
    ∀ p ∈ (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)), p.2 ≠ 0 := fun _ h => h

/-- The complement of the vertical axis of the plane is open. -/
theorem isOpen_preimage_fst_compl_zero :
    IsOpen (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)) :=
  isOpen_compl_singleton.preimage continuous_fst

/-- The complement of the horizontal axis of the plane is open. -/
theorem isOpen_preimage_snd_compl_zero :
    IsOpen (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ) : Set (ℝ × ℝ)) :=
  isOpen_compl_singleton.preimage continuous_snd

/-- The **square** with vertices `(±1, ±1)`, read through a continuous map `g` of the plane to
`X`, as a singular `2`-chain: the triangle `(-1, -1), (1, -1), (1, 1)` minus the triangle
`(-1, -1), (-1, 1), (1, 1)`. -/
noncomputable def squareChain (g : C(ℝ × ℝ, X)) : singularChain X (1 + 1) :=
  Finsupp.single (SingularSimplex.tri g (-1, -1) (1, -1) (1, 1)) 1 -
    Finsupp.single (SingularSimplex.tri g (-1, -1) (-1, 1) (1, 1)) 1

variable {R} in
/-- The value of a `2`-cochain on the square. -/
theorem linearCombination_squareChain {A : Type*} [AddCommGroup A] (g : C(ℝ × ℝ, X))
    (φ : singularCochain X A (1 + 1)) :
    Finsupp.linearCombination ℤ φ (squareChain g) =
      φ (SingularSimplex.tri g (-1, -1) (1, -1) (1, 1)) -
        φ (SingularSimplex.tri g (-1, -1) (-1, 1) (1, 1)) := by
  rw [squareChain, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul]

/-- The image of a triangle read through `g` under a continuous map `f` is the triangle read
through `f ∘ g`. -/
theorem map_tri (f : C(X, Y)) (g : C(ℝ × ℝ, X)) (P₀ P₁ P₂ : ℝ × ℝ) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋1 + 1⦌) (SingularSimplex.tri g P₀ P₁ P₂) =
      SingularSimplex.tri (f.comp g) P₀ P₁ P₂ := by
  refine SingularSimplex.ext_toMap fun z => ?_
  change f (SingularSimplex.toMap (SingularSimplex.tri g P₀ P₁ P₂) z) = _
  rw [SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap,
    SingularSimplex.tri, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The value of a pulled-back cochain on the square read through `g` is the value of the
cochain on the square read through `f ∘ g`. -/
theorem linearCombination_singularCochainMap_squareChain {A : Type*} [AddCommGroup A]
    [Module R A] (f : C(X, Y)) (g : C(ℝ × ℝ, X)) (χ : singularCochain Y A (1 + 1)) :
    Finsupp.linearCombination ℤ (singularCochainMap R A (1 + 1) f χ) (squareChain g) =
      Finsupp.linearCombination ℤ χ (squareChain (f.comp g)) := by
  rw [linearCombination_squareChain, linearCombination_squareChain, singularCochainMap_apply,
    singularCochainMap_apply, map_tri, map_tri]

/-- The boundary of a triangle read through `g`. -/
theorem singularChainBoundary_single_tri (g : C(ℝ × ℝ, X)) (P₀ P₁ P₂ : ℝ × ℝ) :
    singularChainBoundary X (1 + 1) (Finsupp.single (SingularSimplex.tri g P₀ P₁ P₂) 1) =
      Finsupp.single (SingularSimplex.seg g P₁ P₂) 1 -
        Finsupp.single (SingularSimplex.seg g P₀ P₂) 1 +
          Finsupp.single (SingularSimplex.seg g P₀ P₁) 1 := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three, SingularSimplex.δ_zero_tri,
    SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri]
  simp [sub_eq_add_neg]

/-- A segment read through `g` along which the map `g` stays in `S` is a chain carried by
`S`. -/
theorem single_seg_mem_singularChainsIn (g : C(ℝ × ℝ, X)) {S : Set X} {P Q : ℝ × ℝ}
    (h : ∀ t : ℝ, g ((1 - t) • P + t • Q) ∈ S) :
    Finsupp.single (SingularSimplex.seg g P Q) (1 : ℤ) ∈ singularChainsIn X S 1 := by
  refine single_mem_singularChainsIn_of_forall_mem _ (fun s => ?_) 1
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change g (SingularSimplex.affine ![P, Q] s) ∈ S
  rw [SingularSimplex.affine_pair]
  exact h _

/-- The boundary of the square is the sum of a chain carried by `S` and a chain carried by `T`,
when `g` maps the points with non-zero first coordinate into `S` and the points with non-zero
second coordinate into `T`: the two vertical sides lie in `S` and the two horizontal sides in
`T`. -/
theorem singularChainBoundary_squareChain_mem (g : C(ℝ × ℝ, X)) {S T : Set X}
    (hS : ∀ p : ℝ × ℝ, p.1 ≠ 0 → g p ∈ S) (hT : ∀ p : ℝ × ℝ, p.2 ≠ 0 → g p ∈ T) :
    singularChainBoundary X (1 + 1) (squareChain g) ∈
      singularChainsIn X S (1 + 1 - 1) ⊔ singularChainsIn X T (1 + 1 - 1) := by
  have h1 : Finsupp.single (SingularSimplex.seg g (1, -1) (1, 1)) (1 : ℤ) ∈
      singularChainsIn X S 1 :=
    single_seg_mem_singularChainsIn g fun t => hS _ (by simp)
  have h2 : Finsupp.single (SingularSimplex.seg g (-1, -1) (-1, 1)) (1 : ℤ) ∈
      singularChainsIn X S 1 :=
    single_seg_mem_singularChainsIn g fun t => hS _ (by simp; intro h; linarith)
  have h3 : Finsupp.single (SingularSimplex.seg g (-1, -1) (1, -1)) (1 : ℤ) ∈
      singularChainsIn X T 1 :=
    single_seg_mem_singularChainsIn g fun t => hT _ (by simp; intro h; linarith)
  have h4 : Finsupp.single (SingularSimplex.seg g (-1, 1) (1, 1)) (1 : ℤ) ∈
      singularChainsIn X T 1 :=
    single_seg_mem_singularChainsIn g fun t => hT _ (by simp)
  have h : singularChainBoundary X (1 + 1) (squareChain g) =
      (Finsupp.single (SingularSimplex.seg g (1, -1) (1, 1)) 1 -
          Finsupp.single (SingularSimplex.seg g (-1, -1) (-1, 1)) 1) +
        (Finsupp.single (SingularSimplex.seg g (-1, -1) (1, -1)) 1 -
          Finsupp.single (SingularSimplex.seg g (-1, 1) (1, 1)) 1) := by
    rw [squareChain, map_sub, singularChainBoundary_single_tri, singularChainBoundary_single_tri]
    abel
  rw [h]
  exact Submodule.add_mem_sup (Submodule.sub_mem _ h1 h2) (Submodule.sub_mem _ h3 h4)

/-- The boundary of the square of the plane is the sum of a chain in the complement of the
vertical axis and a chain in the complement of the horizontal axis. -/
theorem singularChainBoundary_squareChain_id_mem :
    singularChainBoundary (ℝ × ℝ) (1 + 1) (squareChain (ContinuousMap.id (ℝ × ℝ))) ∈
      singularChainsIn (ℝ × ℝ) (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) ⊔
        singularChainsIn (ℝ × ℝ) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) :=
  singularChainBoundary_squareChain_mem _ (fun _ h => h) fun _ h => h

/-- The same, with the two summands in the other order. -/
theorem singularChainBoundary_squareChain_id_mem_swap :
    singularChainBoundary (ℝ × ℝ) (1 + 1) (squareChain (ContinuousMap.id (ℝ × ℝ))) ∈
      singularChainsIn (ℝ × ℝ) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) ⊔
        singularChainsIn (ℝ × ℝ) (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) := by
  rw [sup_comm]
  exact singularChainBoundary_squareChain_id_mem

/-- The boundary of the square of the plane read through the exchange of the two coordinates is
the sum of a chain in the complement of the vertical axis and a chain in the complement of the
horizontal axis. -/
theorem singularChainBoundary_squareChain_swap_mem :
    singularChainBoundary (ℝ × ℝ) (1 + 1)
        (squareChain (⟨Prod.swap, continuous_swap⟩ : C(ℝ × ℝ, ℝ × ℝ))) ∈
      singularChainsIn (ℝ × ℝ) (Prod.fst ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) ⊔
        singularChainsIn (ℝ × ℝ) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (1 + 1 - 1) := by
  rw [sup_comm]
  exact singularChainBoundary_squareChain_mem _ (fun _ h => h) fun _ h => h

/-- The product of the coboundaries of the step cochains of `f₁` and `f₂` takes the value `1`
on the square read through `g`, when `f₁ ∘ g` and `f₂ ∘ g` are the two coordinates of the
plane. -/
theorem linearCombination_cochainCup_stepCochain_squareChain (f₁ f₂ : X → ℝ) (g : C(ℝ × ℝ, X))
    (h₁ : ∀ p, f₁ (g p) = p.1) (h₂ : ∀ p, f₂ (g p) = p.2) :
    Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul R R) 1 1 (singularCoboundary R X R 0 (stepCochain R f₁))
        (singularCoboundary R X R 0 (stepCochain R f₂))) (squareChain g) = 1 := by
  rw [linearCombination_squareChain, cochainCup_stepCochain_tri, cochainCup_stepCochain_tri]
  norm_num [h₁, h₂]

/-- The product in the other order, of the coboundaries of the step cochains of `f₂` and `f₁`,
takes the value `-1` on the same square. -/
theorem linearCombination_cochainCup_stepCochain_squareChain_swap (f₁ f₂ : X → ℝ)
    (g : C(ℝ × ℝ, X)) (h₁ : ∀ p, f₁ (g p) = p.1) (h₂ : ∀ p, f₂ (g p) = p.2) :
    Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul R R) 1 1 (singularCoboundary R X R 0 (stepCochain R f₂))
        (singularCoboundary R X R 0 (stepCochain R f₁))) (squareChain g) = -1 := by
  rw [linearCombination_squareChain, cochainCup_stepCochain_tri, cochainCup_stepCochain_tri]
  norm_num [h₁, h₂]

end AlgebraicTopology
