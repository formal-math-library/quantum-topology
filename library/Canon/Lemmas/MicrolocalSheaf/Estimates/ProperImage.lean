/-
Micro-support of the direct image along a projection that is proper on the support.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.DirectImage
import Canon.Lemmas.MicrolocalSheaf.Estimates.ModelSpace
import Canon.Lemmas.MicrolocalSheaf.Estimates.StalkExact
import Mathlib.Topology.Compactness.Compact

/-!
# Direct images along projections

If the stalks of the cohomology sheaves of `G` on `V × N` vanish outside `B × N` for a compact `B`,
a covector `(x, ξ)` in the micro-support of the direct image of `G` on `N` comes from a covector
`((v, x), (0, ξ))` in that of `G` with `v` in `B`.

## Main results

* `MicrolocalSheaf.exists_mem_microSupport_of_directImage_snd`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Set Filter Microlocal.Estimates TopCat.SheafComplex
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff Topology

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {V N : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- The projection of `V × N` on `N`. -/
def sndMap (V N : Type u) [TopologicalSpace V] [TopologicalSpace N] :
    TopCat.of (V × N) ⟶ TopCat.of N :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

variable (V) in
/-- The covector over `(v, q.proj)` pulled back from `q` by the projection on `N`. -/
def sndCovector (v : V) (q : Manifold.CotangentBundle 𝓘(ℝ, N) N) :
    Manifold.CotangentBundle 𝓘(ℝ, V × N) (V × N) :=
  ⟨(v, q.proj), (q.2 : N →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ V N)⟩

variable [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × N)))]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N))]

/-- The micro-support of the direct image along a projection proper on the support. -/
theorem exists_mem_microSupport_of_directImage_snd {B : Set V} (hB : IsCompact B)
    (G : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × N))))
    (hG : ∀ (n : ℤ) (p : V × N), p.1 ∉ B → IsZero ((moduleStalk k (p : TopCat.of (V × N))).obj
      ((DerivedCategory.Plus.homologyFunctor _ n).obj G)))
    {q : Manifold.CotangentBundle 𝓘(ℝ, N) N}
    (hq : q ∈ microSupport 𝓘(ℝ, N)
      (DerivedCategory.Plus.ι.obj ((directImagePlus k (sndMap V N)).obj G))) :
    ∃ v ∈ B, sndCovector V v q ∈ microSupport 𝓘(ℝ, V × N) (DerivedCategory.Plus.ι.obj G) := by
  by_contra hne
  push Not at hne
  -- injective models
  let f := sndMap V N
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f
  let L := (DerivedCategory.Plus.modelFunctor _).objPreimage G
  let e := (DerivedCategory.Plus.modelFunctor _).objObjPreimageIso G
  let M := (InjectiveObject.ι _).mapHomotopyCategoryPlus.obj L
  let I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (V × N))) ℤ := M.1.as
  obtain ⟨m, hm⟩ : ∃ m, CochainComplex.IsStrictlyGE M.1.as m :=
    (HomotopyCategory.plus_quotient_obj_iff _).1 M.2
  have : ∀ i, Injective (I.X i) := fun i => (L.1.as.X i).2
  have hb : ∀ i < m, IsZero (I.X i) := fun i hi => CochainComplex.isZero_of_isStrictlyGE M.1.as m i hi
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective _ m
  let eI : DerivedCategory.Q.obj I ≅ DerivedCategory.Plus.ι.obj G :=
    ((DerivedCategory.quotientCompQhIso _).app M.1.as).symm ≪≫ DerivedCategory.Plus.ι.mapIso e
  let P : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of N)) ℤ :=
    ((TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).mapHomologicalComplex _).obj I
  let eP : DerivedCategory.Q.obj P ≅
      DerivedCategory.Plus.ι.obj ((directImagePlus k f).obj G) :=
    ((DerivedCategory.quotientCompQhIso _).app P).symm ≪≫
      DerivedCategory.Plus.ι.mapIso ((adj.rightDerivedOnInjectivesIso.app L).symm ≪≫
        (directImagePlus k f).mapIso e)
  have : ∀ i, Injective (P.X i) := fun i => adj.map_injective _ (L.1.as.X i).2
  have hbP : ∀ i < m, IsZero (P.X i) := fun i hi =>
    Functor.map_isZero (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f) (hb i hi)
  have : P.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 hbP
  have : P.IsKInjective := CochainComplex.isKInjective_of_injective _ m
  have hfl : ∀ i, (I.X i).IsFlasque := fun i => isFlasque_of_injective (I.X i)
  -- the covectors of `N` all whose pullbacks over `B` are outside the micro-support
  let S := microSupportCompl (DerivedCategory.Q.obj I)
  let g : V × (N × (N →L[ℝ] ℝ)) → (V × N) × (V × N →L[ℝ] ℝ) :=
    fun t => ((t.1, t.2.1), t.2.2.comp (ContinuousLinearMap.snd ℝ V N))
  have hg : Continuous g := (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    ((continuous_snd.comp continuous_snd).clm_comp continuous_const)
  let C : Set (N × (N →L[ℝ] ℝ)) := {p | ∀ v ∈ B, g (v, p) ∈ S}
  have hCp : C ∈ 𝓝 (modelCovectorHomeomorph N q) := by
    obtain ⟨u, v, -, hv, hBu, hqv, huv⟩ := generalized_tube_lemma hB
      (isCompact_singleton (x := modelCovectorHomeomorph N q))
      ((isOpen_microSupportCompl (DerivedCategory.Q.obj I)).preimage hg) <| by
        rintro ⟨v, p⟩ ⟨hv, rfl⟩
        show (modelCovectorHomeomorph (V × N)).symm (g (v, modelCovectorHomeomorph N q)) ∉ _
        rw [microSupport_congr eI]
        exact hne v hv
    exact mem_of_superset (hv.mem_nhds (hqv rfl)) fun p hp v hv' => huv ⟨hBu hv', hp⟩
  refine notMem_microSupport_of_isNonCharacteristic hbP (C := C) ?_ hCp
    (by rwa [microSupport_congr eP])
  intro O ψ hψ x hxO hψx hd
  rw [restrictionAcyclicAt_iff]
  intro i W hxW c hc
  -- the test function on the product
  let O' : Opens (V × N) := Opens.comap ⟨Prod.snd, continuous_snd⟩ O
  let Ω' : Opens (TopCat.of (V × N)) := below O' (ψ ∘ (Prod.snd : V × N → N))
  have hψ' : ContDiffOn ℝ 1 (ψ ∘ (Prod.snd : V × N → N)) O' :=
    hψ.comp (s := (O' : Set (V × N))) contDiff_snd.contDiffOn fun _ hp => hp
  have hΩ : ∀ {A : Opens N}, A = below O ψ →
      Opens.comap (⟨Prod.snd, continuous_snd⟩ : C(V × N, N)) A = Ω' := by
    rintro A rfl
    refine Opens.ext (Set.ext fun p => ?_)
    show p.2 ∈ below O ψ ↔ p ∈ Ω'
    rw [mem_below hψ.continuousOn, mem_below hψ'.continuousOn]
    rfl
  let W₀ : Opens (TopCat.of (V × N)) := Opens.comap ⟨Prod.snd, continuous_snd⟩ W
  let c₀ : sec I i (W₀ ⊓ ⊤) := c
  have hc₀ : IsRelCocycle Ω' c₀ := by
    refine ⟨hc.1, ?_⟩
    rw [← hΩ rfl]
    exact hc.2
  -- near the compact fibre
  obtain ⟨O₁, hO₁, hKO₁, b, hb₁, hdb⟩ := exists_isRelCoboundary_of_isCompact (U := Ω') (U' := ⊤)
    hfl hb i (B ×ˢ {x}) (hB.prod isCompact_singleton) (fun p hp => by
      obtain ⟨v, z⟩ := p
      obtain ⟨hv, rfl : z = x⟩ := hp
      refine (restrictionAcyclicAt_iff hfl hb _ _).1
        (isNonCharacteristic_sectionsSystem hb O' (ψ ∘ Prod.snd) hψ' (v, z) hxO hψx ?_)
      have hfd : fderiv ℝ (ψ ∘ Prod.snd) (v, z) =
          (fderiv ℝ ψ z).comp (ContinuousLinearMap.snd ℝ V N) :=
        (((hψ.differentiableOn one_ne_zero).differentiableAt
          (O.2.mem_nhds hxO)).hasFDerivAt.comp (v, z) hasFDerivAt_snd).fderiv
      rw [hfd]
      exact hd v hv)
    W₀ (fun p hp => show p.2 ∈ W from (show p.2 = x from hp.2) ▸ hxW) c₀ hc₀
  obtain ⟨U₁, U₂, hU₁, hU₂, hBU₁, hxU₂, hU⟩ :=
    generalized_tube_lemma hB (isCompact_singleton (x := x)) O₁.isOpen hKO₁
  let W' : Opens N := ⟨U₂, hU₂⟩ ⊓ W
  have hW' : W' ≤ W := inf_le_right
  refine ⟨W', hW', ⟨hxU₂ rfl, hxW⟩, ?_⟩
  let Q : Opens (TopCat.of (V × N)) := Opens.comap ⟨Prod.snd, continuous_snd⟩ W' ⊓ ⊤
  let T : Opens (TopCat.of (V × N)) := ⟨U₁ ×ˢ (W' : Set N), hU₁.prod W'.isOpen⟩
  have hTO : T ≤ O₁ ⊓ ⊤ := fun p hp => ⟨hU ⟨hp.1, hp.2.1⟩, True.intro⟩
  have hTQ : T ≤ Q := fun p hp => ⟨hp.2, True.intro⟩
  have hQ : Q ≤ W₀ ⊓ ⊤ := fun p hp => ⟨hp.1.2, True.intro⟩
  have := hfl (i - 1)
  obtain ⟨b', hb', hbb'⟩ := (hb₁.res hTO).exists_extend hTQ
  -- the corrected cocycle vanishes on the tube
  have hc' : IsRelCocycle (T ⊔ Ω') (res I hQ c₀ - diff I (i - 1) i Q b') := by
    refine ⟨fun j => by rw [map_sub, (hc₀.res hQ).1, TopCat.SheafComplex.diff_diff, sub_zero], ?_⟩
    refine eq_of_cover₂ (V₁ := T) (V₂ := Q ⊓ Ω')
      (show T ≤ Q ⊓ (T ⊔ Ω') from le_inf hTQ le_sup_left)
      (inf_le_inf_left _ le_sup_right)
      (fun p hp => hp.2.elim Or.inl fun h => Or.inr ⟨hp.1, h⟩) ?_ ?_
    · rw [map_zero, res_res, map_sub, res_diff, hbb', ← res_diff, hdb, res_res, res_res, sub_self]
    · rw [map_zero, res_res]
      exact ((hc₀.2.res hQ).sub hb'.diff).res_eq_zero _ inf_le_right
  have hzero : ∀ p : V × N, p.1 ∉ B → RelAcyclicAt I ⊥ ⊤ p := fun p hp =>
    relAcyclicAt_bot_of_isZero_stalk fun n => (hG n p hp).of_iso
      ((moduleStalk k (p : TopCat.of (V × N))).mapIso ((DerivedCategory.homologyFunctor _ n).mapIso eI))
  obtain ⟨b₂, hb₂, hdb₂⟩ := isRelCoboundary_of_forall_relAcyclicAt hfl hb (U' := ⊤) i Q le_top
    (fun p hp => by
      by_cases hpB : p.1 ∈ B
      · exact relAcyclicAt_of_mem (Or.inl ⟨hBU₁ hpB, hp.1⟩)
      · exact relAcyclicAt_of_forall_relAcyclicAt_bot hfl hb
          (O := ⟨Prod.fst ⁻¹' Bᶜ, hB.isClosed.isOpen_compl.preimage continuous_fst⟩)
          (fun y hy => hzero y hy) _ hpB) _ hc'
  have hfin : IsRelCoboundary Ω' (res I hQ c₀) := by
    refine ⟨b₂ + b', (hb₂.mono le_sup_right).add hb', ?_⟩
    rw [map_add, hdb₂, sub_add_cancel]
  rw [← hΩ rfl] at hfin
  exact hfin

end MicrolocalSheaf
