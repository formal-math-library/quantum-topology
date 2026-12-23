/-
The relative singular cohomology of pairs in degrees zero and one, in terms of paths.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.PairCochains

/-!
# Relative cohomology in terms of paths

The relative singular cohomology of a pair in degrees zero and one is the cohomology of the complex
of functions on points and on paths.

## Main definitions

* `StatementNotions.OpenModuli.relH0Equiv`, `StatementNotions.OpenModuli.relH1Equiv`
-/

open AlgebraicTopology Set SingularSimplex SingularCochain

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {A : Set S} {B : Set T}

theorem apply_edgePath_ofPath (c : ∀ x y : S, Path x y → ℤ) {x y : S} (p : Path x y) :
    c _ _ (edgePath (ofPath p)) = c _ _ p :=
  VanKampen.congr_of_forall_eq c _ _ fun t => by
    change toMap (ofPath p) (stdSimplexHomeomorphUnitInterval.symm t) = p t
    rw [toMap_ofPath]
    congr 1

/-- The singular cocycle of a function on paths. -/
theorem edgePath_mem_relativeCocycles {c : ∀ x y : S, Path x y → ℤ} (h : IsRelCocycle A c) :
    (fun e => c _ _ (edgePath e)) ∈ relativeCocycles ℤ S ℤ A 1 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun e he => h.eq_zero _ fun t => he _, ?_⟩
  rw [singularCocycles_one_eq]
  intro s
  beta_reduce
  rw [δ_eq_ofPath_map_stdEdge s 0 1 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 1 0 2 (by funext i; fin_cases i <;> rfl),
    δ_eq_ofPath_map_stdEdge s 2 0 1 (by funext i; fin_cases i <;> rfl), apply_edgePath_ofPath c,
    apply_edgePath_ofPath c, apply_edgePath_ofPath c,
    h.homotopic (stdEdge_homotopic.map (toMap s)), Path.map_trans, h.trans]
  abel

/-- The function on paths of a singular cocycle. -/
theorem isRelCocycle_ofPath {φ : singularCochain S ℤ 1} (h : φ ∈ relativeCocycles ℤ S ℤ A 1) :
    IsRelCocycle A fun _ _ p => φ (ofPath p) := by
  have h' : φ ∈ oneCocycles S ℤ := by
    have := h.2
    rwa [singularCocycles_one_eq] at this
  exact ⟨fun p q => map_ofPath_trans h' p q, fun h => map_ofPath_eq_of_homotopic h' h,
    fun p hp => mem_relativeCochains_iff_forall.1 h.1 _ fun s => by
      rw [toMap_ofPath]
      exact hp _⟩

/-- Singular cocycles of degree `1` are functions on paths. -/
def relCocyclesEquiv (A : Set S) : relativeCocycles ℤ S ℤ A 1 ≃ₗ[ℤ] relCocycles A where
  toFun φ := ⟨fun _ _ p => φ.1 (ofPath p), isRelCocycle_ofPath φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun e => c.1 _ _ (edgePath e), edgePath_mem_relativeCocycles c.2⟩
  left_inv φ := Subtype.ext <| funext fun e => congrArg φ.1 (ofPath_edgePath e)
  right_inv c := Subtype.ext <| funext fun _ => funext fun _ => funext fun p =>
    apply_edgePath_ofPath c.1 p

/-- Singular cochains of degree `0` are functions on points. -/
def relFunctionsEquiv (A : Set S) : relativeCochains ℤ S ℤ A 0 ≃ₗ[ℤ] relFunctions A where
  toFun φ := ⟨fun x => φ.1 (vertexAt x), fun x hx => relativeCochains_zero_vertexAt φ.2 hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun v => f.1 (toMap v default), mem_relativeCochains_iff_forall.2 fun v hv =>
    f.2 _ (hv _)⟩
  left_inv φ := Subtype.ext <| funext fun v => by
    obtain ⟨x, rfl⟩ := exists_vertexAt v
    simp [vertexAt]
  right_inv f := Subtype.ext <| funext fun x => by simp [vertexAt]

/-- The two descriptions of cochains have the same coboundary. -/
theorem relCocyclesEquiv_coboundary (φ : relativeCochains ℤ S ℤ A 0)
    (h : singularCoboundary ℤ S ℤ 0 φ ∈ relativeCocycles ℤ S ℤ A 1) :
    relCocyclesEquiv A ⟨_, h⟩ = relCoboundary A (relFunctionsEquiv A φ) :=
  Subtype.ext <| funext fun _ => funext fun _ => funext fun p => singularCoboundary_zero_ofPath _ p

/-- The cohomology of a pair in degree `0` as a space of functions on points. -/
def relH0Equiv (A : Set S) : relativeCohomology ℤ S ℤ A 0 ≃ₗ[ℤ] LinearMap.ker (relCoboundary A) :=
  (Submodule.quotEquivOfEqBot _ ((Submodule.eq_bot_iff _).2 fun φ h => Subtype.ext h)).trans
    { toFun φ := ⟨relFunctionsEquiv A ⟨φ.1, φ.2.1⟩, by
        rw [LinearMap.mem_ker, ← relCocyclesEquiv_coboundary _ (by
          rw [show singularCoboundary ℤ S ℤ 0 φ.1 = 0 from φ.2.2]
          exact zero_mem _)]
        exact (relCocyclesEquiv A).map_eq_zero_iff.2 (Subtype.ext φ.2.2)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := ⟨((relFunctionsEquiv A).symm f.1).1, ((relFunctionsEquiv A).symm f.1).2, by
        have h := relCocyclesEquiv_coboundary ((relFunctionsEquiv A).symm f.1)
          (singularCoboundaryTo_mem_relativeCocycles 1 ((relFunctionsEquiv A).symm f.1).2)
        rw [LinearEquiv.apply_symm_apply, f.2, LinearEquiv.map_eq_zero_iff] at h
        exact congrArg Subtype.val h⟩
      left_inv φ := Subtype.ext
        (Subtype.ext_iff.1 ((relFunctionsEquiv A).symm_apply_apply ⟨φ.1, φ.2.1⟩) :)
      right_inv f := Subtype.ext ((relFunctionsEquiv A).apply_symm_apply f.1) }

/-- The cohomology of a pair in degree `1` as a space of classes of functions on paths. -/
def relH1Equiv (A : Set S) :
    relativeCohomology ℤ S ℤ A 1 ≃ₗ[ℤ] relCocycles A ⧸ LinearMap.range (relCoboundary A) :=
  Submodule.Quotient.equiv _ _ (relCocyclesEquiv A) <| by
    ext c
    constructor
    · rintro ⟨φ, ⟨ψ, hψ, h⟩, rfl⟩
      refine ⟨relFunctionsEquiv A ⟨ψ, hψ⟩, ?_⟩
      rw [← relCocyclesEquiv_coboundary _ (singularCoboundaryTo_mem_relativeCocycles 1 hψ)]
      exact congrArg (relCocyclesEquiv A) (Subtype.ext h)
    · rintro ⟨f, rfl⟩
      refine ⟨⟨_, singularCoboundaryTo_mem_relativeCocycles 1 ((relFunctionsEquiv A).symm f).2⟩,
        ⟨_, ((relFunctionsEquiv A).symm f).2, rfl⟩, ?_⟩
      refine (relCocyclesEquiv_coboundary _ _).trans ?_
      rw [LinearEquiv.apply_symm_apply]

theorem relH1Equiv_mk (φ : relativeCocycles ℤ S ℤ A 1) :
    relH1Equiv A (Submodule.Quotient.mk φ) = Submodule.Quotient.mk (relCocyclesEquiv A φ) :=
  rfl

variable {f : C(S, T)} {h : MapsTo f A B}

theorem relH0Equiv_map (c : relativeCohomology ℤ T ℤ B 0) :
    (relH0Equiv A (relativeCohomology.map ℤ ℤ 0 f h c)).1 =
      (relRestrict f h).φ₀ (relH0Equiv B c).1 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine Subtype.ext (funext fun x => congrArg φ.1 (ext_toMap fun z => ?_))
  rfl

theorem relCocyclesEquiv_map (φ : relativeCocycles ℤ T ℤ B 1) :
    relCocyclesEquiv A (relativeCocycleMap ℤ ℤ 1 f h φ) =
      (relRestrict f h).φ₁ (relCocyclesEquiv B φ) :=
  Subtype.ext <| funext fun _ => funext fun _ => funext fun p =>
    congrArg φ.1 (toSSet_map_ofPath f p)

/-- The two descriptions of cohomology have the same maps that are bijective on it. -/
theorem bijective_map_of_isQuis (hf : (relRestrict f h).IsQuis) :
    ∀ i < 2, Function.Bijective (relativeCohomology.map ℤ ℤ i f h)
  | 0, _ => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · refine (relH0Equiv B).map_eq_zero_iff.1 (Subtype.ext (hf.inj₀ _ (relH0Equiv B c).2 ?_))
      rw [← relH0Equiv_map, hc, map_zero]
      rfl
    · obtain ⟨g, hg, hgc⟩ := hf.surj₀ _ (relH0Equiv A c).2
      refine ⟨(relH0Equiv B).symm ⟨g, hg⟩, (relH0Equiv A).injective (Subtype.ext ?_)⟩
      rw [relH0Equiv_map, LinearEquiv.apply_symm_apply, hgc]
  | 1, _ => by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
    · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [← (relH1Equiv A).map_eq_zero_iff, relativeCohomology.map_mk, relH1Equiv_mk,
        relCocyclesEquiv_map, Submodule.Quotient.mk_eq_zero] at hc
      obtain ⟨g, hg⟩ := hc
      rw [← (relH1Equiv B).map_eq_zero_iff, relH1Equiv_mk, Submodule.Quotient.mk_eq_zero]
      exact hf.inj₁ _ g hg.symm
    · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨y, g, hy⟩ := hf.surj₁ (relCocyclesEquiv A φ)
      refine ⟨Submodule.Quotient.mk ((relCocyclesEquiv B).symm y), (relH1Equiv A).injective ?_⟩
      rw [relativeCohomology.map_mk, relH1Equiv_mk, relCocyclesEquiv_map,
        LinearEquiv.apply_symm_apply, relH1Equiv_mk, hy, Submodule.Quotient.eq]
      exact ⟨-g, by rw [map_neg, sub_add_cancel_left]⟩

end StatementNotions.OpenModuli
