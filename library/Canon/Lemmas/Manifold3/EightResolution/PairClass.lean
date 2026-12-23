/-
The class of the antidiagonal of `S² × S²`.
-/
import Canon.Lemmas.Manifold.SphereProductCupSquare
import Canon.Lemmas.Manifold3.Quadric.PoleParam

/-!
# The class of the antidiagonal of `S² × S²`

`θ = pr₂^* ρ₂ - pr₁^* ρ₁ - δη` vanishes off the antidiagonal, takes the value `1` on the spheres
`x × S²`, and, on a `4`-chain whose boundary misses the antidiagonal and which is `ε` times a
small cube at a pair of opposite poles, `⟨θ ∪ θ⟩ = -2 ε v` and
`⟨a ∪ θ⟩ = ⟨θ ∪ a⟩ = ε v` for `a = pr₁^* ρ₁`, with a sign `v` that does not depend on the
chain.

* `Manifold3.EightResolution.exists_pairClass`
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

namespace EightResolution

/-- The centre of the first square. -/
def firstCentre : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 3 / 5]

/-- The centre of the second square. -/
def secondCentre : EuclideanSpace ℝ (Fin 2) := !₂[2 / 5, 1 / 5]

/-- The parametrisation of the sphere around the south pole. -/
def firstParam : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Quadric.poleParam firstCentre (-1) (by norm_num)

/-- The parametrisation of the sphere around the north pole. -/
def secondParam : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Quadric.poleParam secondCentre 1 (by norm_num)

/-- The product parametrisation of `S² × S²` around the pair of poles. -/
def pairParam : C(EuclideanSpace ℝ (Fin 4), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun q => (firstParam !₂[q 0, q 1], secondParam !₂[q 2, q 3]), by fun_prop⟩

/-- The pair of poles. -/
def polePair : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := (Quadric.southPole, Quadric.northPole)

/-- The sphere `x × S²`. -/
def verticalSphere (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (ContinuousMap.const _ x).prodMk (ContinuousMap.id _)

/-- The unit triangle. -/
def unitTriangle : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]

/-- **The class of the antidiagonal.** -/
theorem exists_pairClass {o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ) :
    ∃ (θ a : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2) (v : ℝ),
      (v = 1 ∨ v = -1) ∧ singularCoboundary ℝ _ ℝ 2 θ = 0 ∧ singularCoboundary ℝ _ ℝ 2 a = 0 ∧
      IsVanishingOn θ antidiagonalCompl ∧
      (∀ x, Finsupp.linearCombination ℤ θ (singularChainPush 2 (verticalSphere x) μ) = 1) ∧
      (∀ f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Finsupp.linearCombination ℤ a
          (singularChainPush 2 ((ContinuousMap.id _).prodMk f) μ) = 1) ∧
      ∀ (ε : ℤ) (ζ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4),
        singularChainBoundary _ 4 ζ ∈ singularChainsIn _ antidiagonalCompl 3 →
        HomologousRel {polePair}ᶜ ζ
          (ε • affineChain pairParam (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)))) →
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ θ) ζ = -2 * (ε * v) ∧
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a θ) ζ = ε * v ∧
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 θ a) ζ = ε * v := by
  set x₁ := polePair.1 with hx₁
  set x₂ := polePair.2 with hx₂
  let p₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _) := ContinuousMap.fst
  let p₂ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _) := ContinuousMap.snd
  obtain ⟨ρ₁, hρ₁, hρ₁x, hρ₁μ⟩ := exists_cocycle_isVanishingOn_compl_singleton_sphere hμ x₁
  obtain ⟨ρ₂, hρ₂, hρ₂x, hρ₂μ⟩ := exists_cocycle_isVanishingOn_compl_singleton_sphere hμ x₂
  set a := singularCochainMap ℝ ℝ 2 p₁ ρ₁ with ha_def
  set b := singularCochainMap ℝ ℝ 2 p₂ ρ₂ with hb_def
  have ha : singularCoboundary ℝ _ ℝ 2 a = 0 := by
    rw [ha_def, ← singularCochainMap_singularCoboundary, hρ₁, map_zero]
  have hb : singularCoboundary ℝ _ ℝ 2 b = 0 := by
    rw [hb_def, ← singularCochainMap_singularCoboundary, hρ₂, map_zero]
  obtain ⟨η, hη⟩ := exists_isVanishingOn_sub_coboundary (U := antidiagonalCompl)
    fun c hc hc0 => linearCombination_singularCochainMap_snd_sub_fst_eq_zero hμ hρ₁ hρ₂ hρ₁μ
      hρ₂μ hc hc0
  have hv : ∀ (ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2),
      singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0 →
      ∀ (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        Finsupp.linearCombination ℤ ρ
          (singularChainPush 2 (ContinuousMap.const _ x :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) μ) = 0 := by
    intro ρ hρ x
    have : ContractibleSpace ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
      have : Unique ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
        Set.uniqueSingleton x
      infer_instance
    obtain ⟨w, -, hw⟩ := exists_boundary_eq_of_contractibleSpace (k := 1)
      (singularChainPush_mem_singularChainsIn_of_forall 2 (ContinuousMap.const _ x)
        (T := {x}) (fun _ => rfl) μ)
      (by rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero])
    rw [← hw, ← linearCombination_singularCoboundary_eq (R := ℝ), hρ,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  -- the values on the triangles
  have hS : (x₁ : EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • EuclideanSpace.single 2 1 := by
    simp [hx₁, polePair, Quadric.southPole]
  have hN : (x₂ : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) • EuclideanSpace.single 2 1 := by
    simp [hx₂, polePair, Quadric.northPole]
  have hg₁ : firstParam firstCentre = x₁ :=
    Subtype.ext ((Quadric.poleParam_self _ (by norm_num)).trans hS.symm)
  have hg₂ : secondParam secondCentre = x₂ :=
    Subtype.ext ((Quadric.poleParam_self _ (by norm_num)).trans hN.symm)
  have hg₁' : ∀ u, firstParam u = x₁ → u = firstCentre := fun u h =>
    Quadric.eq_of_poleParam_eq _ (by norm_num) ((congrArg Subtype.val h).trans hS)
  have hg₂' : ∀ u, secondParam u = x₂ → u = secondCentre := fun u h =>
    Quadric.eq_of_poleParam_eq _ (by norm_num) ((congrArg Subtype.val h).trans hN)
  obtain ⟨L₁, hL₁⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam firstCentre
    (by norm_num : (-1 : ℝ) ^ 2 = 1) x₁ hS
  obtain ⟨L₂, hL₂⟩ := Quadric.exists_hasFDerivAt_extChartAt_poleParam secondCentre
    (by norm_num : (1 : ℝ) ^ 2 = 1) x₂ hN
  have hli : LinearIndependent ℝ
      ![unitTriangle 1 - unitTriangle 0, unitTriangle 2 - unitTriangle 0] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
    simp [unitTriangle] at h0 h1
    exact ⟨by linarith, h1⟩
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_pos_affine_triangle_eq (u := firstCentre)
    (by norm_num [firstCentre]) (by norm_num [firstCentre]) (by norm_num [firstCentre])
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_pos_affine_triangle_eq (u := secondCentre)
    (by norm_num [secondCentre]) (by norm_num [secondCentre]) (by norm_num [secondCentre])
  have hT₁ := apply_affineSimplex_eq_one_or_neg_one hμ hρ₁ hρ₁x hρ₁μ firstParam hg₁ hg₁' L₁ hL₁
    unitTriangle hli t₁ ht₁ ht₁'
  have hT₂ := apply_affineSimplex_eq_one_or_neg_one hμ hρ₂ hρ₂x hρ₂μ secondParam hg₂ hg₂' L₂ hL₂
    unitTriangle hli t₂ ht₂ ht₂'
  refine ⟨b - a - singularCoboundary ℝ _ ℝ 1 η, a,
    ρ₁ (SingularSimplex.affineSimplex firstParam unitTriangle) *
      ρ₂ (SingularSimplex.affineSimplex secondParam unitTriangle), ?_, ?_, ha, hη, ?_, ?_, ?_⟩
  · rcases hT₁ with h | h <;> rcases hT₂ with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [map_sub, map_sub, ha, hb, singularCoboundary_singularCoboundary, sub_zero, sub_zero]
  · intro x
    have hc : singularChainBoundary _ 2 (singularChainPush 2 (verticalSphere x) μ) = 0 := by
      rw [singularChainBoundary_singularChainPush, hμ.boundary_eq_zero, map_zero]
    rw [linearCombination_sub_cochain, linearCombination_sub_cochain,
      linearCombination_singularCoboundary_eq (R := ℝ), hc, map_zero, sub_zero, ha_def, hb_def,
      linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp, ← singularChainPush_comp]
    have e₁ : p₁.comp (verticalSphere x) = ContinuousMap.const _ x := rfl
    have e₂ : p₂.comp (verticalSphere x) = ContinuousMap.id _ := rfl
    have hid : singularChainPush 2
        (ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) μ = μ :=
      Finsupp.mapDomain_id
    rw [e₁, e₂, hid, hρ₂μ, hv ρ₁ hρ₁ x, sub_zero]
  · intro f
    rw [ha_def, linearCombination_singularCochainMap_eq, ← singularChainPush_comp]
    have e₁ : p₁.comp ((ContinuousMap.id _).prodMk f) = ContinuousMap.id _ := rfl
    have hid : singularChainPush 2
        (ContinuousMap.id (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) μ = μ :=
      Finsupp.mapDomain_id
    rw [e₁, hid, hρ₁μ]
  intro ε ζ hζC hloc
  -- the sets where the two cocycles vanish
  have hA : IsOpen (p₁ ⁻¹' {x₁}ᶜ) := isOpen_compl_singleton.preimage (ContinuousMap.continuous _)
  have hB : IsOpen (p₂ ⁻¹' {x₂}ᶜ) := isOpen_compl_singleton.preimage (ContinuousMap.continuous _)
  have hAB : ({polePair}ᶜ : Set _) ⊆ p₁ ⁻¹' {x₁}ᶜ ∪ p₂ ⁻¹' {x₂}ᶜ := by
    intro y hy
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hy (Prod.ext (not_not.1 h.1) (not_not.1 h.2))
  have hC : antidiagonalCompl ⊆ ({polePair}ᶜ : Set (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    intro y hy h
    rw [Set.mem_singleton_iff] at h
    exact hy (by rw [h]; simp [polePair, Quadric.southPole, Quadric.northPole])
  obtain ⟨ξ, hξ, hξζ⟩ := exists_mem_singularChainsIn_antidiagonalCompl_boundary_eq hζC
    (singularChainBoundary_singularChainBoundary 2 _)
  have hcyc : singularChainBoundary _ 4 (ζ - ξ) = 0 := by rw [map_sub, hξζ, sub_self]
  have hS4 : ∀ c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4,
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4 c = 0 →
      ∃ d : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 5,
        singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 5 d = c :=
    fun c hc => exists_boundary_eq_of_subsingleton_homology 3
      (subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 4)
        (d := 2) (by norm_num) (by norm_num)) hc
  have haa := linearCombination_cochainCup_singularCochainMap_eq_zero p₁ hS4 hρ₁ hρ₁ hcyc
  have hbb := linearCombination_cochainCup_singularCochainMap_eq_zero p₂ hS4 hρ₂ hρ₂ hcyc
  -- the cube around the point
  have hq₁ : ∀ q : EuclideanSpace ℝ (Fin 4), (pairParam q).1 = x₁ → q 0 = 4 / 5 ∧ q 1 = 3 / 5 :=
    fun q hq => by
      have h := hg₁' _ hq
      exact ⟨by simpa [firstCentre] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
        by simpa [firstCentre] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩
  have hq₂ : ∀ q : EuclideanSpace ℝ (Fin 4), (pairParam q).2 = x₂ → q 2 = 2 / 5 ∧ q 3 = 1 / 5 :=
    fun q hq => by
      have h := hg₂' _ hq
      exact ⟨by simpa [secondCentre] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
        by simpa [secondCentre] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩
  have hgc : ∀ q, pairParam q = polePair → q = Manifold.FlatTorus.cubeCentre 4 := by
    intro q hq
    obtain ⟨e0, e1⟩ := hq₁ q (congrArg Prod.fst hq)
    obtain ⟨e2, e3⟩ := hq₂ q (congrArg Prod.snd hq)
    ext j
    fin_cases j <;> simp [Manifold.FlatTorus.cubeCentre_apply, e0, e1, e2, e3] <;> norm_num
  have hZ := singularChainBoundary_boxChain_mem pairParam
    (A := p₁ ⁻¹' {x₁}ᶜ) (B := p₂ ⁻¹' {x₂}ᶜ)
    (fun q hq h => by
      obtain ⟨e0, e1⟩ := hq₁ q h
      rw [e0, e1] at hq
      norm_num at hq)
    (fun q hq h => by
      obtain ⟨e2, e3⟩ := hq₂ q h
      rw [e2, e3] at hq
      norm_num at hq)
  obtain ⟨hab, hba⟩ := linearCombination_cochainCup_boxChain pairParam p₁ p₂ firstParam secondParam
    (fun _ => rfl) (fun _ => rfl) hg₁' hg₂' hρ₁x hρ₂x
  have haA := hρ₁x.singularCochainMap ℝ p₁
  have hbB := hρ₂x.singularCochainMap ℝ p₂
  have hZ' : singularChainBoundary _ 4 (ε • boxChain pairParam) ∈
      singularChainsIn _ (p₁ ⁻¹' {x₁}ᶜ) 3 ⊔ singularChainsIn _ (p₂ ⁻¹' {x₂}ᶜ) 3 := by
    rw [map_zsmul]
    exact Submodule.smul_mem _ _ hZ
  have hloc' : HomologousRel {polePair}ᶜ ζ (ε • boxChain pairParam) :=
    hloc.trans ((homologousRel_boxChain pairParam hgc).symm.zsmul ε)
  have hrel : HomologousRel {polePair}ᶜ (ζ - ξ) (ε • boxChain pairParam) := by
    obtain ⟨w, u, hu, hw⟩ := hloc'
    exact ⟨w, u + ξ, Submodule.add_mem _ hu (singularChainsIn_mono hC 4 hξ), by rw [hw]; abel⟩
  obtain ⟨h1, h2⟩ := linearCombination_cochainCup_eq_of_homologousRel hA hB hAB ha hb haA hbB
    (by rw [hcyc]; exact Submodule.zero_mem _) hZ' hrel
  rw [map_zsmul, hab, zsmul_eq_mul] at h1
  rw [map_zsmul, hba, zsmul_eq_mul] at h2
  refine ⟨linearCombination_cochainCup_eq_neg_two_mul hA hB hAB hC ha hb haA hbB η hη hξ
    hξζ.symm haa hbb hZ' hloc' (by rw [map_zsmul, hab, zsmul_eq_mul]; rfl)
    (by rw [map_zsmul, hba, zsmul_eq_mul]; rfl), ?_, ?_⟩
  · have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a
        (b - a - singularCoboundary ℝ _ ℝ 1 η)) ξ = 0 :=
      (hη.cochainCupAux_right (LinearMap.mul ℝ ℝ) 2 4 a).linearCombination_eq_zero hξ
    have h3 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a
        (singularCoboundary ℝ _ ℝ 1 η)) (ζ - ξ) = 0 :=
      linearCombination_cochainCupAux_coboundary_right_of_cycle (p := 2) (q := 1) (N := 4) rfl
        hcyc η ha
    have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 a (b - a - singularCoboundary ℝ _ ℝ 1 η) =
        cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b - cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a -
          cochainCup (LinearMap.mul ℝ ℝ) 2 2 a (singularCoboundary ℝ _ ℝ 1 η) := by
      rw [map_sub, map_sub]
    conv_lhs => rw [← sub_add_cancel ζ ξ]
    rw [map_add, h0, add_zero, e, linearCombination_sub_cochain,
      linearCombination_sub_cochain, h3, haa, h1, sub_zero, sub_zero]
    rfl
  · have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (b - a - singularCoboundary ℝ _ ℝ 1 η) a) ξ = 0 :=
      (hη.cochainCupAux_left (LinearMap.mul ℝ ℝ) 2 4 a).linearCombination_eq_zero hξ
    have h3 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ _ ℝ 1 η) a) (ζ - ξ) = 0 :=
      linearCombination_cochainCupAux_coboundary_left_of_cycle (p := 1) (q := 2) (N := 4) rfl
        hcyc η ha
    have e : cochainCup (LinearMap.mul ℝ ℝ) 2 2 (b - a - singularCoboundary ℝ _ ℝ 1 η) a =
        cochainCup (LinearMap.mul ℝ ℝ) 2 2 b a - cochainCup (LinearMap.mul ℝ ℝ) 2 2 a a -
          cochainCup (LinearMap.mul ℝ ℝ) 2 2 (singularCoboundary ℝ _ ℝ 1 η) a := by
      rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    conv_lhs => rw [← sub_add_cancel ζ ξ]
    rw [map_add, h0, add_zero, e, linearCombination_sub_cochain,
      linearCombination_sub_cochain, h3, haa, h2, sub_zero, sub_zero]
    rfl

end EightResolution

end Manifold3
