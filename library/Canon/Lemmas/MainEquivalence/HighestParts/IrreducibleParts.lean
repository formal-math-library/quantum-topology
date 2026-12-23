import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations

/-!
# Highest parts of irreducible representations

Let `M` be the Levi subgroup of a dominant one-parameter group `l` of a connected reductive group
`G`, and let `w` be the highest weight of `l` in a representation `V` of `G`. The unipotent radical
of the parabolic subgroup of `l` fixes the part of weight `w`. So a vector of this part that is
singular for `M` is singular for `G`. If `V` is irreducible, it has one line of singular vectors,
so the highest part is an irreducible representation of `M`.

## Main result

* `MainEquivalence.HighestPart.isHighestWeight_functor_obj`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra FDComod

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k H X A L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [CommRing A]
  [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L] {l : X →+ ℤ} [IsAlgClosed k] [CharZero k]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} {T' : BorelTorus k L X}

section Singular

variable {j : H →ₐc[k] L} (hT : T'.torus.comp j = T.torus) (hj : Function.Surjective j)
  [Algebra.FiniteType k L] {ι Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}

include hT hj

/-- The root vectors of the Borel subgroup of a closed subgroup are root vectors of the group. -/
theorem exists_map_eq_of_mem_positiveRoots [Finite ι] [R.IsReduced]
    (G : RootDecomposition T.torus R) {i : ι} (hi : R.root i ∈ T'.positiveRoots)
    {ξ : PointDerivation k H} (hξ : ∀ m : X →+ k, ⁅torusLie T.torus m, ξ⁆ = m (R.root i) • ξ) :
    ∃ η ∈ T'.borelLie, PointDerivation.map j η = ξ := by
  obtain ⟨η, ⟨h1, h2⟩, hη⟩ := (Submodule.ne_bot_iff _).1 hi.2
  have h3 (m : X →+ k) : ⁅torusLie T.torus m, PointDerivation.map j η⁆ =
      m (R.root i) • PointDerivation.map j η := by
    have h4 : torusLie T.torus m = PointDerivation.map j (torusLie T'.torus m) := by
      rw [← hT]
      rfl
    rw [h4, ← LieHom.map_lie, (T'.mem_weightSpace_iff_forall_lie).1 h1, map_smul]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (G.mem_span_rootVec h3)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (G.mem_span_rootVec hξ)
  have ha0 : a ≠ 0 := fun h => hη (PointDerivation.ext fun x => by
    obtain ⟨x, rfl⟩ := hj x
    rw [h, zero_smul] at ha
    rw [← PointDerivation.toForm_map, ← ha, map_zero, map_zero]
    rfl)
  exact ⟨(b * a⁻¹) • η, Submodule.smul_mem _ _ h2, by
    rw [map_smul, ← ha, smul_smul, inv_mul_cancel_right₀ ha0, hb]⟩

variable (G : RootDecomposition T.torus R) {b : R.Base}
  (F : TriangularFrame T.torus b) (hR : T.positiveRoots = R.root '' {i | b.IsPos i})
  (hl : T.IsDominant l) (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})
  {V : FDComod k H} {w : ℤ}
  (hV : ∀ n, w < n → weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) V n = ⊥)
  {Z : FDComod k L} {f : Z →ₗ[k] V}
  (hf : ∀ φ z, f (act φ Z z) = act (φ ∘ₗ j.toCoalgHom.toLinearMap) V (f z))
  (hw : ∀ z, f z ∈ weightSpace ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) V w)
  [Finite ι] [R.IsReduced]

include G hR hl hpos hV hf hw

/-- Singular vectors of a Levi subgroup are singular vectors of the group if their degree is the
highest one. -/
theorem isSingular_apply {ν : X} {z : Z} (hz : z ∈ weightSpace T'.torus Z ν)
    (hst : IsStableUnder T'.borel (k ∙ z)) (h0 : f z ≠ 0) :
    l ν = w ∧ (F.weightRep V).IsSingular ν (f z) := by
  classical
  have h1 : f z ∈ weightSpace T.torus V ν := SatakeCategory.mem_weightSpace_of_act _ fun χ => by
    have h2 := hf (weightFunctional T'.torus χ) z
    rw [act_weightFunctional_eq _ _ hz, apply_ite f, map_zero] at h2
    rw [h2, ← hT]
    rfl
  have hν : l ν = w := by
    by_contra h
    exact h0 (Submodule.disjoint_def.1 ((iSupIndep_weightSpace _ V).pairwiseDisjoint h) _
      (mem_weightSpace_comp h1) (hw z))
  refine ⟨hν, h1, fun i => ?_⟩
  have h2 : R.root i ∈ T.positiveRoots :=
    hR ▸ Set.mem_image_of_mem _ (b.isPos_of_mem_support i.2)
  have h3 : V.lieAction (F.e i) (f z) ∈ weightSpace T.torus V (ν + R.root i) :=
    (F.weightRep V).e_mem i ν _ h1
  rcases (hl _ h2).eq_or_lt with h4 | h4
  · obtain ⟨η, hη, h5⟩ := exists_map_eq_of_mem_positiveRoots hT hj G
      (hpos ▸ ⟨h2, h4.symm⟩) (F.lie_torus_e · i)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (coact_mem_range_mkQ_iff.1
      (hst z (Submodule.mem_span_singleton_self z)) _ (T'.mem_borelLie.1 hη))
    have h6 : V.lieAction (F.e i) (f z) = c • f z := by
      rw [← map_smul, hc, hf, ← h5]
      rfl
    have h7 : ν + R.root i ≠ ν := fun h => R.ne_zero i (by simpa using h)
    exact Submodule.disjoint_def.1 ((iSupIndep_weightSpace T.torus V).pairwiseDisjoint h7) _ h3
      (h6 ▸ Submodule.smul_mem _ c h1)
  · have h5 := mem_weightSpace_comp (l := l) h3
    rw [hV _ (by rw [map_add, hν]; omega)] at h5
    exact h5

/-- The representations of a Levi subgroup in the highest degree contain singular vectors. -/
theorem exists_isSingular_apply (hL : IsReductive k L) [ConnectedSpace (PrimeSpectrum L)]
    [Nontrivial Z] (hi : Function.Injective f) : ∃ (ν : X) (z : Z), z ≠ 0 ∧ l ν = w ∧
      T'.IsHighestWeight Z ν ∧ (F.weightRep V).IsSingular ν (f z) := by
  have : Algebra.Smooth k L := hL.1
  obtain ⟨χ, hχ⟩ : ∃ χ, weightSpace T'.torus Z χ ≠ ⊥ := by
    by_contra! h
    have h1 := iSup_weightSpace T'.torus Z
    simp only [h, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨S, s, _, hs, -⟩ :=
    SatakeCategory.exists_simple_hom_of_weight T'.torus hL.isActSemisimple Z hχ
  obtain ⟨ι', _, R', -, _, ⟨G'⟩⟩ := hL.exists_rootDecomposition T'.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T'.torus_surjective T'.isMaximalTorus
      hL hξ
  obtain ⟨b', F', -, -, hF'⟩ := G'.exists_triangularFrame_borelLie
  obtain ⟨ν, hν, -⟩ := BorelTorus.existsUnique_isHighestWeight hF' S
  obtain ⟨x, hx, hx0⟩ := (BorelTorus.isHighestWeight_iff hF').1 hν
  have h0 : Hom.toLinearMap s x ≠ 0 := fun h => hx0 (hs (h.trans (map_zero _).symm))
  have h1 : (F'.weightRep Z).IsSingular ν (Hom.toLinearMap s x) :=
    ⟨SatakeCategory.map_mem_weightSpace _ s hx.mem, fun i => by
      refine (LinearMap.congr_fun (act_comm _ s) x).symm.trans ?_
      exact (congrArg (Hom.toLinearMap s) (hx.e_eq_zero i)).trans (map_zero _)⟩
  have h2 := isSingular_apply hT hj G F hR hl hpos hV hf hw h1.mem
    ((BorelTorus.isStableLine_iff hF').2 ⟨ν, _, h1, h0, rfl⟩).2
    fun h => h0 (hi (h.trans (map_zero f).symm))
  exact ⟨ν, _, h0, h2.1, (BorelTorus.isHighestWeight_iff hF').2 ⟨_, h1, h0⟩, h2.2⟩

end Singular

namespace HighestPart

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {π : H →ₐc[k] A}
  {ι : A →ₐc[k] L} {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : T'.torus.comp (ι.comp π) = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) {V : FDComod.{u, u} k H} [Simple V]
  {μ : X} (hμ : T.IsHighestWeight V μ) {w : ℤ} (hw : levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (corestrictObj (ofDegree k H w) V))

include hH hl hD hT hpos hμ

/-- The degree of an irreducible representation is at least that of its highest weight. The highest
part in this degree is irreducible, and all others are zero. -/
theorem isHighestWeight_functor_obj : l μ ≤ w ∧
    (l μ = w → Simple (D.functor.obj ⟨_, hw⟩) ∧ T'.IsHighestWeight (D.functor.obj ⟨_, hw⟩) μ) ∧
    (l μ < w → Subsingleton (D.functor.obj ⟨_, hw⟩)) := by
  have hL := hD.isReductive hH
  have := hD.connectedSpace
  have := hD.finiteType
  have : Algebra.Smooth k H := hH.1
  obtain ⟨κ, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨b, F, -, hR, hF⟩ := G.exists_triangularFrame_borelLie
  let ψ := (AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus
  let P : (levelRepresentations ψ).FullSubcategory := ⟨_, hw⟩
  let W := D.functor.obj P
  let i : W →ₗ[k] V := Hom.toLinearMap (D.incl.app P)
  have hi : Function.Injective i := D.injective P
  have hf (φ : L →ₗ[k] k) (z : W) :
      i (act φ W z) = act (φ ∘ₗ (ι.comp π).toCoalgHom.toLinearMap) V (i z) := by
    have h1 : (φ ∘ₗ (graphHom (ι.comp π) 1).toCoalgHom.toLinearMap) ∘ₗ
        (ofDegree k H w).toLinearMap = φ ∘ₗ (ι.comp π).toCoalgHom.toLinearMap :=
      LinearMap.ext fun a => congrArg φ (graphHom_one_ofDegree a)
    refine (LinearMap.congr_fun (act_comm φ (D.incl.app P)) z).trans ?_
    rw [← h1, ← act_corestrictObj, ← act_corestrictObj]
    rfl
  have hr (v : V) : v ∈ LinearMap.range i ↔ v ∈ weightSpace ψ V w := by
    rw [← zero_add w, ← mem_weightSpace_levelCocharacter]
    exact (D.range_eq P).symm ▸ Iff.rfl
  have hV (n : ℤ) (hn : w < n) : weightSpace ψ V n = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv =>
    (Submodule.eq_bot_iff _).1 (hw (n - w) (by omega)) v
      (mem_weightSpace_levelCocharacter.2 (by rwa [sub_add_cancel]))
  obtain ⟨v, hv, hv0⟩ := (BorelTorus.isHighestWeight_iff hF).1 hμ
  have hvμ : v ∈ weightSpace ψ V (l μ) := mem_weightSpace_comp hv.mem
  have key (Z : FDComod k L) [Nontrivial Z] (s : Z ⟶ W)
      (hs : Function.Injective (Hom.toLinearMap s)) : l μ = w ∧ T'.IsHighestWeight Z μ ∧
        ∃ z, i (Hom.toLinearMap s z) = v := by
    obtain ⟨ν, z, hz, hν, h1, h2⟩ := exists_isSingular_apply hT (fun x => by
        obtain ⟨a, ha⟩ := hD.surjective (ρ x)
        exact ⟨a, (congrArg ι ha).trans (DFunLike.congr_fun hD.comp_eq x)⟩)
      G F hR hl hpos hV (f := i ∘ₗ Hom.toLinearMap s)
      (fun φ z => (congrArg i (LinearMap.congr_fun (act_comm φ s) z)).trans (hf φ _))
      (fun z => (hr _).1 ⟨_, rfl⟩) hL (hi.comp hs)
    have := Fintype.ofFinite κ
    obtain ⟨rfl, t, ht⟩ := (TriangularFrame.simple_iff_isSimple (F := F)).1 ‹Simple V›
      |>.exists_smul_eq h2 (fun h => hz ((hi.comp hs) (h.trans (map_zero (i ∘ₗ _)).symm))) hv hv0
    exact ⟨hν, h1, t • z, (map_smul (i ∘ₗ Hom.toLinearMap s) t z).trans ht⟩
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · by_contra! h
    exact hv0 ((Submodule.eq_bot_iff _).1 (hV _ h) v hvμ)
  · obtain ⟨x, hx⟩ := (hr v).2 (h ▸ hvμ)
    have hx0 : x ≠ 0 := fun h => hv0 (by rw [← hx, h, map_zero])
    have : Nontrivial W := ⟨x, 0, hx0⟩
    have h1 (S : Submodule k W) (hS : ∀ φ : L →ₗ[k] k, ∀ w ∈ S, act φ W w ∈ S) (h0 : S ≠ ⊥) :
        x ∈ S := by
      have : Nontrivial (ofStable W S hS) := (Submodule.nontrivial_iff_ne_bot (p := S)).2 h0
      obtain ⟨-, -, z, hz⟩ := key (ofStable W S hS) (ofStableι W S hS) Subtype.val_injective
      exact hi (hz.trans hx.symm) ▸ z.2
    refine ⟨simple_of_forall_act_stable W fun S hS => ?_,
      (key W (𝟙 W) Function.injective_id).2.1⟩
    obtain ⟨S', hc, hS'⟩ := hL.isActSemisimple W S hS
    by_contra! h2
    refine hx0 (Submodule.disjoint_def.1 hc.disjoint x (h1 S hS h2.1) (h1 S' hS' fun h => h2.2 ?_))
    rw [← hc.sup_eq_top, h, sup_bot_eq]
  · by_contra h1
    have : Nontrivial W := not_subsingleton_iff_nontrivial.1 h1
    exact h.ne (key W (𝟙 W) Function.injective_id).1

end HighestPart

end MainEquivalence

end
