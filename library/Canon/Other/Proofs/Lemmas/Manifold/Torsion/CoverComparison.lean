import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplex
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.LocallyPathConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Comparison of maximal abelian coverings

Any two maximal abelian coverings of a finite CW complex are compared by the equivariant map over
the space that sends one chosen point over the base point to another.
-/

noncomputable section

namespace Canon

open Topology

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The total space of a covering of a locally path connected space is locally path connected. -/
theorem IsLocalHomeomorph.locallyPathConnectedSpace_of_target {E : Type*} [TopologicalSpace E]
    [LocallyPathConnectedSpace X] {p : E → X} (hp : IsLocalHomeomorph p) :
    LocallyPathConnectedSpace E := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro e u hu he
  obtain ⟨φ, heφ, rfl⟩ := hp e
  have hU : IsOpen (u ∩ φ.source) := hu.inter φ.open_source
  have : LocallyPathConnectedSpace φ.target := φ.open_target.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.isOpenEmbedding.locallyPathConnectedSpace
  let u' : Set φ.source := Subtype.val ⁻¹' u
  refine Filter.mem_of_superset ((φ.open_source.isOpenMap_subtype_val _
    ((hu.preimage continuous_subtype_val).pathComponentIn ⟨e, heφ⟩)).mem_nhds
    ⟨⟨e, heφ⟩, mem_pathComponentIn_self (show (⟨e, heφ⟩ : φ.source) ∈ u' from he), rfl⟩) ?_
  refine ((isPathConnected_pathComponentIn (F := u') (x := ⟨e, heφ⟩) he).image
    continuous_subtype_val).subset_pathComponentIn
    ⟨⟨e, heφ⟩, mem_pathComponentIn_self (show (⟨e, heφ⟩ : φ.source) ∈ u' from he), rfl⟩
    (Set.image_subset_iff.2 pathComponentIn_subset)

namespace MaximalAbelianCover

variable (P' P : MaximalAbelianCover X x)

/-- An equivariant map over the space between maximal abelian coverings of a locally path
connected space, with a given value at one point over the base point. -/
theorem exists_map [LocallyPathConnectedSpace X] (x₀' : P'.proj ⁻¹' {x}) (x₀ : P.proj ⁻¹' {x}) :
    ∃ ψ : C(P'.Total, P.Total), ψ x₀' = x₀ ∧ (∀ e, P.proj (ψ e) = P'.proj e) ∧
      ∀ (h : Abelianization (FundamentalGroup X x)) (e : P'.Total), ψ (h • e) = h • ψ e := by
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  have hcov' := P'.isQuotientCoveringMap.isCoveringMap
  have := P'.pathConnected
  have := IsLocalHomeomorph.locallyPathConnectedSpace_of_target hcov'.isLocalHomeomorph
  let f : C(P'.Total, X) := ⟨P'.proj, hcov'.continuous⟩
  have he : P.proj x₀ = f x₀' := x₀.2.trans x₀'.2.symm
  obtain ⟨ψ, ⟨hψ0, hψ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts_of_range_le
    (f := f) (a₀ := (x₀' : P'.Total)) (e₀ := (x₀ : P.Total)) he (by
      rintro _ ⟨γ, rfl⟩
      rw [← P.isQuotientCoveringMap.ker_monodromyPerm (⟨x₀, he⟩ : P.proj ⁻¹' {f x₀'})]
      rw [MonoidHom.mem_ker]
      let c : FundamentalGroup X x :=
        Path.Homotopic.Quotient.cast (FundamentalGroup.map f x₀' γ) x₀'.2.symm x₀'.2.symm
      have h1 : hcov'.monodromy c x₀' = x₀' :=
        hcov'.monodromy_eq_of_map_eq (FundamentalGroup.toPath γ) (by
          obtain ⟨γ⟩ := γ
          rfl)
      have hof : Abelianization.of c = 1 :=
        smul_injective P' (x₀' : P'.Total) ((P'.monodromy_eq c x₀').symm.trans
          ((congrArg Subtype.val h1).trans (one_smul _ _).symm))
      have h2 : hcov.monodromy c x₀ = x₀ :=
        Subtype.ext ((P.monodromy_eq c x₀).trans (by rw [hof, one_smul]))
      have h3 := (P.isQuotientCoveringMap.monodromy_eq_id_iff x₀).mpr h2
      ext e
      change (hcov.monodromy (FundamentalGroup.map f x₀' γ) e : P.Total) = e
      have key : ∀ {y : X} (hy : x = y) (d : Path.Homotopic.Quotient x x) (e : P.proj ⁻¹' {y}),
          hcov.monodromy d = id →
          (hcov.monodromy (d.cast hy.symm hy.symm) e : P.Total) = e := by
        rintro y rfl d e hd
        rw [Path.Homotopic.Quotient.cast_rfl_rfl, hd]
        rfl
      refine Eq.trans ?_ (key x₀'.2.symm c e h3)
      obtain ⟨γ⟩ := γ
      rfl)
  have hproj : ∀ e, P.proj (ψ e) = P'.proj e := fun e => congrFun hψ e
  refine ⟨ψ, hψ0, hproj, fun h e => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : FundamentalGroup X x, Abelianization.of g = h :=
    QuotientGroup.mk_surjective h
  have hpt : ψ (Abelianization.of g • (x₀' : P'.Total))
      = Abelianization.of g • ψ (x₀' : P'.Total) := by
    rw [hψ0, ← P.monodromy_eq g x₀, ← P'.monodromy_eq g x₀']
    symm
    refine congrArg Subtype.val (hcov.monodromy_eq_of_map_eq (ey := ⟨ψ (hcov'.monodromy g x₀'),
      (hproj _).trans (hcov'.monodromy g x₀').2⟩)
      (((hcov'.liftPathQuotient g x₀').map ψ).cast hψ0.symm rfl) ?_)
    have key : ∀ {a b : P'.Total} (γ : Path.Homotopic.Quotient a b) {u v : P.Total} (hu : u = ψ a)
        (hv : v = ψ b) {y y' : X} (hy : y = P'.proj a) (hy' : y' = P'.proj b)
        (hy₁ : P.proj u = y) (hy₁' : P.proj v = y') (δ : Path.Homotopic.Quotient y y'),
        γ.map ⟨P'.proj, hcov'.continuous⟩ = δ.cast hy.symm hy'.symm →
        ((γ.map ψ).cast hu hv).map ⟨P.proj, hcov.continuous⟩ = δ.cast hy₁ hy₁' := by
      rintro a b γ u v rfl rfl y y' rfl rfl hy₁ hy₁' δ hγ
      rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hγ
      subst hγ
      obtain ⟨γ⟩ := γ
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hproj (γ t)))
    exact key (hcov'.liftPathQuotient g x₀') hψ0.symm rfl x₀'.2.symm
      (hcov'.monodromy g x₀').2.symm x₀.2 _ g (hcov'.map_liftPathQuotient g x₀')
  refine congrFun (hcov.eq_of_comp_eq
    (ψ.continuous.comp (MaximalAbelianCover.continuous_smul P' (Abelianization.of g)))
    ((MaximalAbelianCover.continuous_smul P (Abelianization.of g)).comp ψ.continuous) ?_
    (x₀' : P'.Total) hpt) e
  funext a
  simp only [Function.comp_apply, hproj, P'.isQuotientCoveringMap.map_smul,
    P.isQuotientCoveringMap.map_smul]


/-- An equivariant map over the space sends the monodromy of a point to that of its image. -/
theorem map_monodromy {ψ : C(P'.Total, P.Total)} (hψ : ∀ e, P.proj (ψ e) = P'.proj e)
    {y z : X} (γ : Path.Homotopic.Quotient y z) (e : P'.proj ⁻¹' {y}) :
    ψ (P'.isQuotientCoveringMap.isCoveringMap.monodromy γ e)
      = P.isQuotientCoveringMap.isCoveringMap.monodromy γ ⟨ψ e, (hψ e).trans e.2⟩ := by
  obtain ⟨γ⟩ := γ
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  have hcov' := P'.isQuotientCoveringMap.isCoveringMap
  let Γ := hcov'.liftPath γ (e : P'.Total) (γ.source.trans e.2.symm)
  have h : ψ.comp Γ = hcov.liftPath γ (ψ e) (γ.source.trans ((hψ e).trans e.2).symm) :=
    (hcov.eq_liftPath_iff' _).mpr ⟨funext fun t =>
      (hψ _).trans (congrFun (hcov'.liftPath_lifts _ _ _) t),
      congrArg ψ (hcov'.liftPath_zero _ _ _)⟩
  exact congr($h 1)

variable [CWComplex (Set.univ : Set X)] {n : ℕ} {a : Cell X n} {P' P}

/-- A lift of a cell followed by a map over the space. -/
def mapLift (ψ : C(P'.Total, P.Total)) (hψ : ∀ e, P.proj (ψ e) = P'.proj e) (L : CellLift P' n a) :
    CellLift P n a where
  map := ψ.comp L.map
  proj_map v := (hψ _).trans (L.proj_map v)

theorem map_cellChain {ψ : C(P'.Total, P.Total)} (hψ : ∀ e, P.proj (ψ e) = P'.proj e)
    (heq : ∀ (h : Abelianization (FundamentalGroup X x)) (e : P'.Total), ψ (h • e) = h • ψ e)
    (L : CellLift P' n a) (c : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x))) :
    ((SingularChainsOver.map ℤ ψ).f n).hom (P'.cellChain L c)
      = P.cellChain (mapLift ψ hψ L) c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => rw [cellChain_zero, cellChain_zero, map_zero]
  | add a b ha hb => rw [cellChain_add, map_add, ha, hb, cellChain_add]
  | single h m =>
    rw [cellChain_single, cellChain_single, map_zsmul, SingularChainsOver.map_simplexChain]
    congr 2
    ext t
    exact heq h _

end MaximalAbelianCover

namespace CellularChainComplex

open MaximalAbelianCover AlgebraicTopology CategoryTheory

variable [CWComplex (Set.univ : Set X)] [T2Space X] {P' P : MaximalAbelianCover X x}

/-- The image of a cellular complex under an equivariant map over the space between coverings. -/
def mapCover (K : CellularChainComplex P') (ψ : C(P'.Total, P.Total))
    (hψ : ∀ e, P.proj (ψ e) = P'.proj e)
    (heq : ∀ (h : Abelianization (FundamentalGroup X x)) (e : P'.Total), ψ (h • e) = h • ψ e) :
    CellularChainComplex P where
  complex := K.complex
  order := K.order
  orientation := K.orientation
  lift i j := mapLift ψ hψ (K.lift i j)
  differential_spec i j := by
    obtain ⟨v, hv, h⟩ := K.differential_spec i j
    have hmem : ∀ {m : ℕ} {A : Set X} {c : (singularChainsOver ℤ P'.Total).X m},
        c ∈ chainsSupportedIn ℤ m (P'.proj ⁻¹' A) →
        ((SingularChainsOver.map ℤ ψ).f m).hom c ∈ chainsSupportedIn ℤ m (P.proj ⁻¹' A) := by
      intro m A c hc
      refine (show chainsSupportedIn ℤ m (P'.proj ⁻¹' A) ≤ (chainsSupportedIn ℤ m
        (P.proj ⁻¹' A)).comap ((SingularChainsOver.map ℤ ψ).f m).hom from
        Submodule.span_le.mpr ?_) hc
      rintro _ ⟨σ, hσ, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, SingularChainsOver.map_simplexChain]
      refine SingularChainsOver.simplexChain_mem ?_
      rintro _ ⟨t, rfl⟩
      change P.proj (ψ (σ t)) ∈ A
      rw [hψ]
      exact hσ ⟨t, rfl⟩
    refine ⟨_, hmem hv, ?_⟩
    have h' := hmem h
    have hd : ∀ u, ((SingularChainsOver.map ℤ ψ).f i).hom
        (((singularChainsOver ℤ P'.Total).d (i + 1) i).hom u)
        = ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
          (((SingularChainsOver.map ℤ ψ).f (i + 1)).hom u) := fun u =>
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        ((SingularChainsOver.map ℤ ψ).comm (i + 1) i)) u).symm
    simp only [map_sub, map_sum, map_zsmul, map_cellChain hψ heq, hd,
      SingularChainsOver.map_simplexChain] at h'
    rw [map_zsmul]
    exact h'

end CellularChainComplex

end Canon

end
