import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyExtension
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.FamilySpheres
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.RationalBridge

/-!
# Spheres of an infinite loop space and the homology of the spectrum

A relation between the classes of based simplices holds, up to torsion, between the slant chains of
their families at all late stages.  So a sphere with zero image in rational homology has a null
multiple, the spheres vanish in a degree in which the chains of late stages are torsion, and span a
line in one in which any two of these are dependent.

## Main definitions

* `StableMappingClass.IsTorsionAway`: a positive multiple is null away from a set.

## Main results

* `StableMappingClass.exists_power_extension`: null multiples.
* `StableMappingClass.mapH_eq_zero_of_torsion`, `StableMappingClass.exists_span_of_dependent`.
-/

noncomputable section

namespace StableMappingClass

open CategoryTheory Limits Opposite Canon Canon.CubeLoop CobordismProgram Set
  StableMappingClass.RationalLoop
open scoped unitInterval Topology Topology.Homotopy

/-- A positive multiple of a chain is null away from a set. -/
def IsTorsionAway {X : Type} [TopologicalSpace X] {n : ℕ} (A : Set X) (z : singularChains X n) :
    Prop :=
  ∃ e : ℕ, 0 < e ∧ IsNullAway A (e • z)

namespace IsTorsionAway

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X} {z w : singularChains X n}

/-- A null chain is torsion. -/
theorem of_null (h : IsNullAway A z) : IsTorsionAway A z :=
  ⟨1, one_pos, by rwa [one_nsmul]⟩

/-- Multiples of null chains are null. -/
theorem isNullAway_nsmul (h : IsNullAway A z) : ∀ k : ℕ, IsNullAway A (k • z)
  | 0 => by rw [zero_nsmul]; exact isNullAway_of_mem (zero_mem _)
  | k + 1 => by rw [succ_nsmul]; exact (isNullAway_nsmul h k).add h

/-- Torsion chains add. -/
theorem add (hz : IsTorsionAway A z) (hw : IsTorsionAway A w) : IsTorsionAway A (z + w) := by
  obtain ⟨e, he, hz⟩ := hz
  obtain ⟨e', he', hw⟩ := hw
  refine ⟨e' * e, Nat.mul_pos he' he, ?_⟩
  rw [nsmul_add, mul_nsmul' z e' e, mul_comm e' e, mul_nsmul' w e e']
  exact (isNullAway_nsmul hz e').add (isNullAway_nsmul hw e)

end IsTorsionAway

variable {E : SequentialSpectrum.{0}} {q r n : ℕ}

/-- The suspension of a space of a spectrum, continued constantly outside the interval. -/
def stageSigma (E : SequentialSpectrum.{0}) (r : ℕ) : C(E.space r × ℝ, E.space (r + 1)) :=
  (E.structMap r).comp
    (((⟨projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩ : C(ℝ, I)).comp
      ContinuousMap.snd).prodMk ContinuousMap.fst)

/-- The suspension is constant outside the other points times the open interval. -/
theorem mapsTo_stageSigma : MapsTo (stageSigma E r)
    (({E.base r}ᶜ : Set (E.space r)) ×ˢ Ioo (0 : ℝ) 1)ᶜ
    ({E.base (r + 1)}ᶜ)ᶜ := by
  rintro ⟨x, s⟩ hp
  rw [compl_compl]
  show E.structMap r (projIcc (0 : ℝ) 1 zero_le_one s, x) = E.base (r + 1)
  by_cases hx : x = E.base r
  · rw [hx]
    exact E.structMap_base _ _
  · by_cases h0 : 0 < s
    · rw [projIcc_of_right_le zero_le_one (not_lt.1 fun h1 => hp ⟨hx, h0, h1⟩)]
      exact E.structMap_one _ _
    · rw [projIcc_of_le_left zero_le_one (not_lt.1 h0)]
      exact E.structMap_zero _ _

/-- The slant chain of a suspension is the suspended slant chain. -/
theorem slantChain_succ (c : singularChains (loopStage E r) n) :
    slantChain E (r + 1) n (pushChain (loopStageSucc E r).hom n c) =
      pushChain (stageSigma E r) (n + r + 1)
        (prismChain (E.space r) 1 (n + r) (slantChain E r n c)) := by
  show pushChain (evalStage E (r + 1)) _ (crossCube _ (r + 1) n _) =
    pushChain (stageSigma E r) _ (prismChain _ 1 _ (pushChain (evalStage E r) _ _))
  rw [crossCube_pushChain, ← pushChain_prismChain]
  show pushChain (evalStage E (r + 1)) _ (pushChain _ _ (pushChain (consCoord _ r) _ _)) = _
  refine (pushChain_comp _ _ _).symm.trans
    ((pushChain_comp _ _ _).symm.trans (Eq.trans ?_ (pushChain_comp _ _ _)))
  refine congrArg (fun φ => pushChain φ (n + r + 1) _) (ContinuousMap.ext fun p => ?_)
  show E.structMap r (toUnitCube (r + 1) (Fin.cons p.2 p.1.2 : Fin (r + 1) → ℝ) 0,
    p.1.1 fun i => toUnitCube (r + 1) (Fin.cons p.2 p.1.2 : Fin (r + 1) → ℝ) i.succ) =
      E.structMap r (projIcc (0 : ℝ) 1 zero_le_one p.2, p.1.1 (toUnitCube r p.1.2))
  simp only [toUnitCube, ContinuousMap.coe_mk, Fin.cons_zero, Fin.cons_succ]

/-- Torsion slant chains stay so at the later stages. -/
theorem isTorsionAway_slantChain_stageUp {c : singularChains (loopStage E r) n}
    (h : IsTorsionAway ({E.base r}ᶜ) (slantChain E r n c)) :
    ∀ j, IsTorsionAway ({E.base (r + j)}ᶜ)
      (slantChain E (r + j) n (pushChain (stageUp E r j) n c))
  | 0 => by
    rw [show stageUp E r 0 = ContinuousMap.id _ from rfl, pushChain_id]
    exact h
  | j + 1 => by
    obtain ⟨e, he, hn⟩ := isTorsionAway_slantChain_stageUp h j
    refine ⟨e, he, ?_⟩
    rw [show stageUp E r (j + 1) = (loopStageSucc E (r + j)).hom.comp (stageUp E r j) from rfl,
      pushChain_comp]
    change IsNullAway ({E.base (r + j + 1)}ᶜ) (e • slantChain E (r + j + 1) n _)
    rw [slantChain_succ, ← map_nsmul, ← map_nsmul]
    exact (isNullAway_prismChain hn).pushChain _ mapsTo_stageSigma

/-- The cycle of a family. -/
def familyChain (τ : SingularSimplex (loopStage E r) n) : singularChains (loopStage E r) n :=
  τ.toChain - SingularSimplex.toChain
    (ContinuousMap.const _ GenLoop.const : SingularSimplex (loopStage E r) n)

/-- The cycle of a family at a later stage. -/
theorem pushChain_familyChain (τ : SingularSimplex (loopStage E r) n) (j : ℕ) :
    pushChain (stageUp E r j) n (familyChain τ) = familyChain ((stageUp E r j).comp τ) := by
  rw [familyChain, familyChain, map_sub, pushChain_toChain, pushChain_toChain]
  refine congrArg (_ - ·) (congrArg SingularSimplex.toChain (ContinuousMap.ext fun _ => ?_))
  exact stageUp_const r j

/-- The slant chain of a family and of its cycle differ by a null chain. -/
theorem isNullAway_slantChain_familyChain_sub (τ : SingularSimplex (loopStage E r) n) :
    IsNullAway ({E.base r}ᶜ) (slantChain E r n τ.toChain - slantChain E r n (familyChain τ)) := by
  rw [familyChain, map_sub, sub_sub_cancel]
  refine isNullAway_slantChain E r (isNullAway_of_mem (toChain_mem_chainsOf ?_))
  rw [compl_compl]
  rintro _ ⟨t, rfl⟩
  rfl

/-- The slant chain of the cycle of a family is a cycle away from the other points. -/
theorem isCycleAway_slantChain_familyChain {τ : SingularSimplex (loopStage E r) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) :
    IsCycleAway ({E.base r}ᶜ) (slantChain E r (n + 1) (familyChain τ)) := by
  refine isCycleAway_slantChain E r ?_
  rw [isCycleAway_succ, compl_compl, familyChain, map_sub, singularBoundary_toChain,
    singularBoundary_toChain]
  refine sub_mem (sum_mem fun i _ => zsmul_mem (toChain_mem_chainsOf ?_) _)
    (sum_mem fun i _ => zsmul_mem (toChain_mem_chainsOf ?_) _)
  · rintro _ ⟨t, rfl⟩
    exact hτ _ ⟨i, facetInclusion_apply_self i t⟩
  · rintro _ ⟨t, rfl⟩
    rfl

/-- A family whose slant chain is torsion has a torsion class. -/
theorem exists_nsmul_familyClass_eq_zero_of_pos [PathConnectedSpace (E.space r)] (hr : 0 < r)
    {τ : SingularSimplex (loopStage E r) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const)
    (h : IsTorsionAway ({E.base r}ᶜ) (slantChain E r (n + 1) (familyChain τ))) :
    ∃ b, 0 < b ∧ b • familyClass hτ = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  obtain ⟨e, he, hn⟩ := h
  refine exists_nsmul_familyClass_eq_zero hτ he ?_
  have := hn.add (IsTorsionAway.isNullAway_nsmul (isNullAway_slantChain_familyChain_sub τ) e)
  rwa [← nsmul_add, add_sub_cancel] at this

open scoped Simplicial

/-- The cycle of a family in the chains of the infinite loop space. -/
theorem colimit_rationalChain_familyChain {τ : SingularSimplex (loopStage E r) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) :
    ((freeS.map (colimit.ι (loopSystem E) r)).app (op ⦋n + 1⦌)).hom
        (rationalChain (loopStage E r) (n + 1) (familyChain τ)) =
      ((freeS.map (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι).app (op ⦋n + 1⦌)).hom
        (sphereCycle (componentMonoid E).one (familySimplex hτ) (isBased_familySimplex hτ)).1 := by
  rw [familyChain, map_sub, rationalChain_toChain, rationalChain_toChain]
  refine ((map_sub ((freeS.map (colimit.ι (loopSystem E) r)).app (op ⦋n + 1⦌)).hom _ _).trans ?_)
  refine Eq.trans ?_ (map_sub ((freeS.map (vertexComponent (infiniteLoop.obj E)
    (baseVertex E)).ι).app (op ⦋n + 1⦌)).hom _ _).symm
  refine congrArg₂ (· - ·) ((map_simplexElt _ _ _).trans
    (map_simplexElt (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι (op ⦋n + 1⦌)
      (familySimplex hτ)).symm) ?_
  exact (map_simplexElt _ _ _).trans ((congrArg simplexElt (map_baseVertex r (n + 1)).symm).trans
    (map_simplexElt (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι (op ⦋n + 1⦌)
      (basePoint (componentMonoid E).one (n + 1))).symm)

/-- A relation between the classes of families is, up to torsion, one between their chains at a
later stage. -/
theorem exists_relation_stage {τ τ₁ τ₂ : SingularSimplex (loopStage E r) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const)
    (hτ₁ : ∀ t ∈ simplexFrontier (n + 1), τ₁ t = GenLoop.const)
    (hτ₂ : ∀ t ∈ simplexFrontier (n + 1), τ₂ t = GenLoop.const) (a b : ℤ)
    (h : familySphere hτ = a • familySphere hτ₁ + b • familySphere hτ₂) :
    ∃ j, IsTorsionAway ({E.base (r + j)}ᶜ) (slantChain E (r + j) (n + 1)
      (pushChain (stageUp E r j) (n + 1)
        (familyChain τ - (a • familyChain τ₁ + b • familyChain τ₂)))) := by
  let one := (componentMonoid E).one
  let z := sphereCycle one (familySimplex hτ) (isBased_familySimplex hτ)
  let z₁ := sphereCycle one (familySimplex hτ₁) (isBased_familySimplex hτ₁)
  let z₂ := sphereCycle one (familySimplex hτ₂) (isBased_familySimplex hτ₂)
  have hz : classOf _ n (z - (a • z₁ + b • z₂)) = 0 := by
    rw [map_sub, map_add, map_zsmul, map_zsmul, sub_eq_zero]
    exact h
  obtain ⟨w, hw⟩ := (classOf_eq_zero_iff _).1 hz
  let F := ((freeS.map (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι).app
    (op ⦋n + 1 + 1⦌)).hom
  obtain ⟨s, hs, v, hv⟩ := exists_stage_boundary (colimit.isColimit (loopSystem E))
    (rationalChain (loopStage E r) (n + 1)
      (familyChain τ - (a • familyChain τ₁ + b • familyChain τ₂))) ⟨F w, by
      refine (map_boundaryMap (M := freeS.obj (baseComponent E))
        (freeS.map (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι) w).symm.trans ?_
      rw [hw, map_sub (rationalChain _ _), map_add (rationalChain _ _), map_zsmul, map_zsmul]
      have ez : ∀ (c : ℤ) (y : cycles (freeS.obj (baseComponent E)) n),
          ((freeS.map (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι).app
            (op ⦋n + 1⦌)).hom (c • y).1 = c • ((freeS.map (vertexComponent (infiniteLoop.obj E)
              (baseVertex E)).ι).app (op ⦋n + 1⦌)).hom y.1 := fun c y =>
        map_zsmul (((freeS.map (vertexComponent (infiniteLoop.obj E) (baseVertex E)).ι).app
          (op ⦋n + 1⦌)).hom.comp (cycles (freeS.obj (baseComponent E)) n).subtype) c y
      simp only [colimit.cocone_ι, Submodule.coe_sub, Submodule.coe_add, ez, map_sub, map_add]
      let G := ((freeS.map (colimit.ι (loopSystem E) r)).app (op ⦋n + 1⦌)).hom
      refine Eq.trans ?_ ((map_sub G _ _).trans (congrArg (_ - ·) ((map_add G _ _).trans
        (congrArg₂ (· + ·) (map_zsmul G a _) (map_zsmul G b _))))).symm
      exact congrArg₂ (· - ·) (colimit_rationalChain_familyChain hτ).symm (congrArg₂ (· + ·)
        (congrArg (a • ·) (colimit_rationalChain_familyChain hτ₁).symm)
        (congrArg (b • ·) (colimit_rationalChain_familyChain hτ₂).symm))⟩
  obtain ⟨j, rfl⟩ := Nat.le.dest hs
  refine ⟨j, ?_⟩
  rw [Subsingleton.elim (homOfLE hs) (homOfLE (r.le_add_right j)), loopSystem_map_stageUp] at hv
  obtain ⟨e, he, u, hu⟩ := exists_boundary_eq_nsmul ⟨v, hv.trans (rationalChain_pushChain _ _)⟩
  refine ⟨e, he, ?_⟩
  rw [← map_nsmul]
  refine isNullAway_slantChain E _ ⟨u, ?_⟩
  rw [hu]
  convert zero_mem (chainsWithin ({GenLoop.const}ᶜ : Set (loopStage E (r + j)))ᶜ (n + 1))
  exact sub_self _

/-- A multiple of a family. -/
theorem exists_family_zsmul {τ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const) (a : ℤ) :
    ∃ (s : ℕ) (ρ : SingularSimplex (loopStage E s) (n + 1))
      (hρ : ∀ t ∈ simplexFrontier (n + 1), ρ t = GenLoop.const),
      familySphere hρ = a • familySphere hτ := by
  obtain ⟨k, rfl | rfl⟩ := a.eq_nat_or_neg
  · obtain ⟨s, ρ, hρ, -, -, e⟩ := exists_family_power hτ k
    exact ⟨s, ρ, hρ, e.trans (natCast_zsmul _ _).symm⟩
  · obtain ⟨s, ρ, hρ, -, -, e⟩ := exists_family_power hτ k
    obtain ⟨y, hy, ey⟩ := exists_sphereClass_neg (isBased_familySimplex hρ)
    obtain ⟨s', υ, hυ, rfl⟩ := exists_familySimplex_eq hy
    exact ⟨s', υ, hυ, ey.trans ((congrArg Neg.neg e).trans (by rw [neg_zsmul, natCast_zsmul]))⟩

/-- Any two families with dependent slant chains at late stages have dependent classes. -/
theorem exists_dependent_familySphere
    (h : ∀ q, ∃ r, q < r ∧ PathConnectedSpace (E.space r) ∧
      ∀ z z' : singularChains (E.space r) (n + 1 + r), IsCycleAway ({E.base r}ᶜ) z →
        IsCycleAway ({E.base r}ᶜ) z' →
          ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧ IsTorsionAway ({E.base r}ᶜ) (a • z + a' • z'))
    {τ₁ : SingularSimplex (loopStage E q) (n + 1)}
    (hτ₁ : ∀ t ∈ simplexFrontier (n + 1), τ₁ t = GenLoop.const) {q' : ℕ}
    {τ₂ : SingularSimplex (loopStage E q') (n + 1)}
    (hτ₂ : ∀ t ∈ simplexFrontier (n + 1), τ₂ t = GenLoop.const) :
    ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧ a • familySphere hτ₁ + a' • familySphere hτ₂ = 0 := by
  obtain ⟨r, hr, -, hdep⟩ := h (max q q')
  obtain ⟨σ₁, hσ₁, e₁, -⟩ := exists_family_of_le hτ₁ (show q ≤ r by omega)
  obtain ⟨σ₂, hσ₂, e₂, -⟩ := exists_family_of_le hτ₂ (show q' ≤ r by omega)
  obtain ⟨a, a', hne, htor⟩ := hdep _ _ (isCycleAway_slantChain_familyChain hσ₁)
    (isCycleAway_slantChain_familyChain hσ₂)
  refine ⟨a, a', hne, ?_⟩
  obtain ⟨s₁, ρ₁, hρ₁, f₁⟩ := exists_family_zsmul hτ₁ a
  obtain ⟨s₂, ρ₂, hρ₂, f₂⟩ := exists_family_zsmul hτ₂ a'
  obtain ⟨s, ρ, hρ, eρ, -⟩ := exists_family_mul hρ₁ hρ₂
  obtain ⟨hm, em⟩ := sphereClass_mul (componentMonoid E) (componentMonoid_mul_one E)
    (isBased_familySimplex hρ₁) (isBased_familySimplex hρ₂)
  have hρsum : familySphere hρ = a • familySphere hτ₁ + a' • familySphere hτ₂ :=
    (((sphereClass_congr rfl eρ (isBased_familySimplex hρ)).trans em).trans
      (congrArg₂ (· + ·) f₁ f₂))
  -- all three at one stage above `r`
  obtain ⟨i, hi⟩ := Nat.le.dest (le_max_left r s)
  obtain ⟨υ, hυ, eυ, -⟩ := exists_family_of_le hρ (show s ≤ r + i by omega)
  let υ₁ := (stageUp E r i).comp σ₁
  let υ₂ := (stageUp E r i).comp σ₂
  have hυ₁ := frontier_stageUp hσ₁ i
  have hυ₂ := frontier_stageUp hσ₂ i
  have g : ∀ {p p' : ℕ} {x : SingularSimplex (loopStage E p) (n + 1)}
      {y : SingularSimplex (loopStage E p') (n + 1)}
      (hx : ∀ t ∈ simplexFrontier (n + 1), x t = GenLoop.const)
      (hy : ∀ t ∈ simplexFrontier (n + 1), y t = GenLoop.const),
      familySimplex hx = familySimplex hy → familySphere hx = familySphere hy :=
    fun hx hy e => sphereClass_congr rfl e (isBased_familySimplex hx)
  have g₁ : familySphere hυ₁ = familySphere hτ₁ :=
    g hυ₁ hτ₁ ((Subtype.ext (stageSimplex_stageUp σ₁ i)).trans e₁)
  have g₂ : familySphere hυ₂ = familySphere hτ₂ :=
    g hυ₂ hτ₂ ((Subtype.ext (stageSimplex_stageUp σ₂ i)).trans e₂)
  obtain ⟨j, hrel⟩ := exists_relation_stage hυ hυ₁ hυ₂ a a'
    ((g hυ hρ eυ).trans (by rw [g₁, g₂, hρsum]))
  obtain ⟨R, hR, hRc, -⟩ := h (r + i + j)
  obtain ⟨l, rfl⟩ := Nat.le.dest hR.le
  let c := a • familyChain υ₁ + a' • familyChain υ₂
  have hc : IsTorsionAway ({E.base (r + i)}ᶜ) (slantChain E (r + i) (n + 1) c) := by
    have e : c = pushChain (stageUp E r i) (n + 1) (a • familyChain σ₁ + a' • familyChain σ₂) := by
      rw [map_add, map_zsmul, map_zsmul, pushChain_familyChain, pushChain_familyChain]
    rw [e]
    refine isTorsionAway_slantChain_stageUp ?_ i
    rw [map_add, map_zsmul, map_zsmul]
    exact htor
  have hj := hrel.add (isTorsionAway_slantChain_stageUp hc j)
  rw [← map_add, ← map_add, sub_add_cancel, pushChain_familyChain] at hj
  have hl := isTorsionAway_slantChain_stageUp hj l
  rw [pushChain_familyChain] at hl
  have hυ' := frontier_stageUp (frontier_stageUp hυ j) l
  obtain ⟨d, hd, hd0⟩ := exists_nsmul_familyClass_eq_zero_of_pos (by omega) hυ' hl
  have he : familySimplex hυ' = familySimplex hυ :=
    (Subtype.ext (stageSimplex_stageUp _ l)).trans
      (Subtype.ext (a1 := familySimplex (frontier_stageUp hυ j)) (stageSimplex_stageUp υ j))
  rw [← hρsum, ← g hυ hρ eυ, ← g hυ' hυ he]
  exact familySphere_eq_zero_of_torsion hυ' hd hd0

/-- Every sphere is homotopic to that of a family. -/
theorem exists_family_homotopic (b : (∂Δ[n + 2] : SSet.{0}) ⟶ baseComponent E) :
    ∃ (q : ℕ) (τ : SingularSimplex (loopStage E q) (n + 1))
      (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const),
      Homotopic b (faceSphere (componentMonoid E).one (familySimplex hτ)
        (isBased_familySimplex hτ)) := by
  obtain ⟨s, hs, hb⟩ := exists_based_homotopic (e := (componentMonoid E).one)
    (fun v => nonempty_edge_component (baseVertex E)
      (HigherCat.mem_componentsSubcomplex_zero.2 rfl) v) b
  obtain ⟨q, τ, hτ, rfl⟩ := exists_familySimplex_eq hs
  exact ⟨q, τ, hτ, hb⟩

/-- A sphere with zero image in rational homology has a null multiple. -/
theorem exists_power_extension
    (h : ∀ q, ∃ r, q < r ∧ PathConnectedSpace (E.space r))
    (b : (∂Δ[n + 2] : SSet.{0}) ⟶ baseComponent E) (hb : mapH b (n + 1) = 0) :
    ∃ k > 0, ∃ c, (∂Δ[n + 2]).ι ≫ c = b ≫ (componentMonoid E).power k := by
  obtain ⟨q, τ, hτ, hbτ⟩ := exists_family_homotopic b
  have h0 : familySphere hτ = 0 := by
    obtain ⟨c, hc⟩ := exists_mapH_faceSphere_eq (isBased_familySimplex hτ)
    rw [← Homotopic.mapH_eq hbτ, hb] at hc
    exact hc.symm
  obtain ⟨j, hrel⟩ := exists_relation_stage hτ hτ hτ 0 0 (by rw [h0, zero_smul, add_zero])
  obtain ⟨R, hR, hRc⟩ := h (q + j)
  obtain ⟨l, rfl⟩ := Nat.le.dest hR.le
  have ht := isTorsionAway_slantChain_stageUp hrel l
  rw [zero_smul, add_zero, sub_zero, pushChain_familyChain, pushChain_familyChain] at ht
  obtain ⟨d, hd, hd0⟩ := exists_nsmul_familyClass_eq_zero_of_pos (by omega)
    (frontier_stageUp (frontier_stageUp hτ j) l) ht
  replace hd0 : d • familyClass hτ = 0 := by
    rw [← familyClass_stageUp hτ j, ← familyClass_stageUp (frontier_stageUp hτ j) l]
    exact hd0
  obtain ⟨k, hk, c, hc⟩ := exists_filler_power hτ hd hd0
  obtain ⟨c', hc', -⟩ := exists_extension_homotopic (∂Δ[n + 2]).ι c
    ((Homotopic.of_eq hc).trans (hbτ.symm.comp_right ((componentMonoid E).power k)))
  exact ⟨k, hk, c', hc'⟩

/-- Where the chains of late stages are torsion the spheres vanish in rational homology. -/
theorem mapH_eq_zero_of_torsion
    (h : ∀ q, ∃ r, q < r ∧ PathConnectedSpace (E.space r) ∧
      ∀ z : singularChains (E.space r) (n + 1 + r), IsCycleAway ({E.base r}ᶜ) z →
        IsTorsionAway ({E.base r}ᶜ) z)
    (b : (∂Δ[n + 2] : SSet.{0}) ⟶ baseComponent E) : mapH b (n + 1) = 0 := by
  obtain ⟨q, τ, hτ, hbτ⟩ := exists_family_homotopic b
  obtain ⟨R, hR, hRc, htor⟩ := h q
  obtain ⟨υ, hυ, e, -⟩ := exists_family_of_le hτ hR.le
  obtain ⟨d, hd, hd0⟩ := exists_nsmul_familyClass_eq_zero_of_pos (by omega) hυ
    (htor _ (isCycleAway_slantChain_familyChain hυ))
  have h0 : familySphere hτ = 0 :=
    (sphereClass_congr rfl e (isBased_familySimplex hυ)).symm.trans
      (familySphere_eq_zero_of_torsion hυ hd hd0)
  refine LinearMap.ext fun c => ?_
  rw [Homotopic.mapH_eq hbτ, LinearMap.zero_apply]
  have := mapH_faceSphere_mem_span (isBased_familySimplex hτ) c
  rwa [show sphereClass _ _ _ = familySphere hτ from rfl, h0, Submodule.span_zero_singleton,
    Submodule.mem_bot] at this

/-- Where any two chains of late stages are dependent the spheres span at most a line. -/
theorem exists_span_of_dependent
    (h : ∀ q, ∃ r, q < r ∧ PathConnectedSpace (E.space r) ∧
      ∀ z z' : singularChains (E.space r) (n + 1 + r), IsCycleAway ({E.base r}ᶜ) z →
        IsCycleAway ({E.base r}ᶜ) z' →
          ∃ a a' : ℤ, (a ≠ 0 ∨ a' ≠ 0) ∧ IsTorsionAway ({E.base r}ᶜ) (a • z + a' • z')) :
    ∃ u : homol (freeS.obj (baseComponent E)) (n + 1),
      ∀ (b : (∂Δ[n + 2] : SSet.{0}) ⟶ baseComponent E) (z),
        mapH b (n + 1) z ∈ Submodule.span ℚ {u} := by
  suffices ∃ u, ∀ (q : ℕ) (τ : SingularSimplex (loopStage E q) (n + 1))
      (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const),
      familySphere hτ ∈ Submodule.span ℚ {u} by
    obtain ⟨u, hu⟩ := this
    refine ⟨u, fun b z => ?_⟩
    obtain ⟨q, τ, hτ, hbτ⟩ := exists_family_homotopic b
    rw [Homotopic.mapH_eq hbτ]
    exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (hu q τ hτ))
      (mapH_faceSphere_mem_span (isBased_familySimplex hτ) z)
  by_cases hall : ∀ (q : ℕ) (τ : SingularSimplex (loopStage E q) (n + 1))
      (hτ : ∀ t ∈ simplexFrontier (n + 1), τ t = GenLoop.const), familySphere hτ = 0
  · exact ⟨0, fun q τ hτ => by rw [hall q τ hτ]; exact zero_mem _⟩
  push Not at hall
  obtain ⟨q₀, τ₀, hτ₀, hne⟩ := hall
  refine ⟨familySphere hτ₀, fun q τ hτ => Submodule.mem_span_singleton.2 ?_⟩
  obtain ⟨a, a', hnz, hrel⟩ := exists_dependent_familySphere h hτ hτ₀
  rw [← Int.cast_smul_eq_zsmul ℚ a, ← Int.cast_smul_eq_zsmul ℚ a'] at hrel
  have ha : (a : ℚ) ≠ 0 := fun ha => by
    rw [ha, zero_smul, zero_add] at hrel
    exact hnz.elim (fun h => h (Int.cast_eq_zero.1 ha))
      fun h => hne ((smul_eq_zero.1 hrel).resolve_left (Int.cast_ne_zero.2 h))
  refine ⟨-((a' : ℚ) / a), ?_⟩
  rw [eq_comm, ← sub_eq_zero, neg_smul, sub_neg_eq_add, ← smul_right_injective _ ha |>.eq_iff,
    smul_zero, smul_add, smul_smul, mul_div_cancel₀ _ ha]
  exact hrel

end StableMappingClass
