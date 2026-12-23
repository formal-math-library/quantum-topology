import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CoverSheet
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PiecePush
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# The covering of a piece and its sheet over the surface

A part into which a compact set can be pushed has a covering of the manifold with its group, to
which the set lifts. When the paths of the set between points of a surface are homotopic into the
surface, all these points lie, lifted, on one sheet over the surface, and this sheet carries the
group of the covering when the surface is π₁-injective.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.exists_pieceCover`
* `Canon.injective_map_pathComponentIn`, `Canon.isClosed_pathComponentIn_preimage`
* `Canon.exists_sheet`
-/

noncomputable section

open Set Topology Filter Function
open scoped unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- A connected manifold has, for a path component of a part into which a compact set can be
pushed, a covering to which the set lifts and in which the lifted part carries the group. -/
theorem IsTopologicalManifoldWithBoundary.exists_pieceCover {M : Type} [TopologicalSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {P K : Set M} (hPc : IsPathConnected P)
    [LocallyPathConnectedSpace P] (hPK : P ⊆ K) {Φ : I × M → M}
    (hΦ : ContinuousOn Φ (univ ×ˢ K)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦP : ∀ s, ∀ x ∈ P, Φ (s, x) ∈ P) (hΦ1 : ∀ x ∈ K, Φ (1, x) ∈ P) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : X → M) (G : M → X),
      IsCoveringMap π ∧ T2Space X ∧ PathConnectedSpace X ∧
      IsTopologicalManifoldWithBoundary 3 X ∧ (∀ x : X, Subsingleton (π_ 2 X x)) ∧
      (∀ x, x ∈ manifoldBoundary 3 X ↔ π x ∈ manifoldBoundary 3 M) ∧
      ContinuousOn G K ∧ (∀ z ∈ K, π (G z) = z) ∧
      ∀ x ∈ G '' P, ∀ y ∈ G '' P, ∀ Γ : Path x y,
        ∃ Γ' : Path x y, (∀ t, Γ' t ∈ G '' P) ∧ Γ.Homotopic Γ' := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyPathConnectedSpace
  obtain ⟨y₀, hy₀, -⟩ := id hPc
  have := isPathConnected_iff_pathConnectedSpace.1 hPc
  obtain ⟨W, _, p, hp⟩ := hM.exists_isUniversalCover
  let ι : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨X, _, π, hπ, e, hX, hrange⟩ :=
    hp.exists_isCoveringMap_range_eq y₀ (FundamentalGroup.map ι ⟨y₀, hy₀⟩).range
  have := t2Space_of_isCoveringMap hπ
  have := secondCountableTopology_of_isCoveringMap hπ
  have hbd : ∀ z : X, z ∈ manifoldBoundary 3 X ↔ π z ∈ manifoldBoundary 3 M := fun z => by
    obtain ⟨φ, hz, hφ⟩ := hπ.isLocalHomeomorph z
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hz, ← hφ]
  have hXm : IsTopologicalManifoldWithBoundary 3 X := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    obtain ⟨φ, hz, hφ⟩ := hπ.isLocalHomeomorph z
    obtain ⟨ψ, hψ⟩ := hM.exists_chart (π z)
    exact ⟨φ.trans ψ, hz, show φ z ∈ ψ.source by rwa [← hφ]⟩
  obtain ⟨F, hF0, hF⟩ := (hπ.existsUnique_continuousMap_lifts_of_range_le (f := ι)
    (a₀ := ⟨y₀, hy₀⟩) e.2 hrange.ge).exists
  classical
  let F' : M → X := fun y => if h : y ∈ P then F ⟨y, h⟩ else e
  have hF'P : ∀ y (h : y ∈ P), F' y = F ⟨y, h⟩ := fun y h => dif_pos h
  obtain ⟨G, hG, hπG, hGP⟩ := hπ.exists_lift_of_push hPK (F := F')
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact F.continuous.congr fun z => (hF'P z z.2).symm)
    (fun y hy => by rw [hF'P y hy]; exact congrFun hF ⟨y, hy⟩) hΦ hΦ0 hΦP hΦ1
  have hGF : ∀ y : P, G y = F y := fun y => (hGP y.2).trans (hF'P y y.2)
  refine ⟨X, _, π, G, hπ, inferInstance, hX, hXm,
    fun z => have := hπ₂ (π z); hπ.subsingleton_homotopyGroup_total one_le_two z, hbd, hG, hπG, ?_⟩
  have hA : IsPathConnected (G '' P) := hPc.image' (hG.mono hPK)
  let a : G '' P := ⟨G y₀, mem_image_of_mem G hy₀⟩
  refine fun x hx y hy Γ => exists_path_homotopic_of_surjective hA (a := a) (fun γ => ?_) hx hy Γ
  -- a loop of the covering is below a loop of the part
  have hae : (e : X) = a := by
    show (e : X) = G y₀
    rw [hGF ⟨y₀, hy₀⟩, hF0]
  obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  let Γe : Path (e : X) e := Γ.cast hae hae
  have he2 : (⟨π, hπ.continuous⟩ : C(X, M)) (e : X) = y₀ := e.2
  have hmem : FundamentalGroup.mapOfEq ⟨π, hπ.continuous⟩ he2 (FundamentalGroup.fromPath (qmk Γe)) ∈
      (FundamentalGroup.map ι ⟨y₀, hy₀⟩).range := hrange ▸ ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := hmem
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  let l' : Path (a : G '' P) a :=
    ⟨⟨fun t => ⟨G (l t), mem_image_of_mem G (l t).2⟩,
      (hG.comp_continuous (continuous_subtype_val.comp l.continuous)
        fun t => hPK (l t).2).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : P => G z) l.source),
      Subtype.ext (congrArg (fun z : P => G z) l.target)⟩
  refine ⟨FundamentalGroup.fromPath (qmk l'), ?_⟩
  refine hπ.injective_path_homotopic_map _ _ ?_
  have hπa : π a = y₀ := hπG y₀ (hPK hy₀)
  have key : ∀ {x₁ x₂ : M} (h₁ : x₂ = x₁) (u v : Path x₁ x₁),
      (u.cast h₁ h₁).Homotopic (v.cast h₁ h₁) → qmk u = qmk v := fun {x₁ x₂} h₁ u v h => by
    subst h₁
    exact Path.Homotopic.Quotient.eq.2 h
  refine key hπa.symm _ _ ?_
  have hg2 := hg.trans (FundamentalGroup.mapOfEq_apply ..)
  have hg' : ((l.map ι.continuous)).Homotopic ((Γe.map hπ.continuous).cast he2.symm he2.symm) :=
    Path.Homotopic.Quotient.eq.1 hg2
  exact (congrArg₂ Path.Homotopic
    (Path.ext (funext fun t => hπG _ (hPK (l t).2))) (Path.ext (funext fun t => rfl))).mpr hg'

/-- A sheet of a covering over a π₁-injective set is π₁-injective in it. -/
theorem injective_map_pathComponentIn {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {π : X → M} (hπ : IsCoveringMap π) {S : Set M} (hSinj : IsPi1Injective S) {a : X}
    (ha : a ∈ π ⁻¹' S) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(pathComponentIn (π ⁻¹' S) a, X)) ⟨a, mem_pathComponentIn_self ha⟩) := by
  refine (fundamentalGroup_map_injective_iff _ _).2 fun γ hγ => ?_
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hc : IsCoveringMap (S.restrictPreimage π) := hπ.restrictPreimage S
  let lL : Path (⟨a, ha⟩ : π ⁻¹' S) ⟨a, ha⟩ :=
    l.map (continuous_inclusion pathComponentIn_subset)
  have h0 : qmk lL = qmk (Path.refl _) := hc.injective_path_homotopic_map _ _ <| by
    refine (fundamentalGroup_map_injective_iff _ _).1 (hSinj _) _ ?_ |>.trans ?_
    · show qmk _ = qmk _
      exact congrArg (fun q => Path.Homotopic.Quotient.map q
        (⟨π, hπ.continuous⟩ : C(X, M))) hγ
    · rfl
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 h0
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  have hHA : ∀ w, (H w : X) ∈ pathComponentIn (π ⁻¹' S) a := fun w => by
    have hr : IsPathConnected (range fun w => (H w : X)) :=
      isPathConnected_range (continuous_subtype_val.comp H.continuous)
    refine ((hr.joinedIn a ⟨(0, 0), ?_⟩ _ (mem_range_self w)).mono (range_subset_iff.2 fun v =>
      (H v).2))
    simp [lL]
  rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
  exact ⟨⟨⟨⟨fun w => ⟨H w, hHA w⟩, (continuous_subtype_val.comp H.continuous).subtype_mk _⟩,
    fun t => Subtype.ext (congrArg (Subtype.val : ↥(π ⁻¹' S) → X) (H.map_zero_left t)),
    fun t => Subtype.ext (congrArg (Subtype.val : ↥(π ⁻¹' S) → X) (H.map_one_left t))⟩,
    fun s t ht => Subtype.ext (congrArg (Subtype.val : ↥(π ⁻¹' S) → X) (H.prop' s t ht))⟩⟩

/-- A path component of the preimage of a closed set under a covering is closed when the set is
locally path connected. -/
theorem isClosed_pathComponentIn_preimage {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    {π : X → M} (hπ : IsCoveringMap π) {S : Set M} (hS : IsClosed S) [LocallyPathConnectedSpace S]
    {a : X} (ha : a ∈ π ⁻¹' S) : IsClosed (pathComponentIn (π ⁻¹' S) a) := by
  have : LocallyPathConnectedSpace ↥(π ⁻¹' S) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph (hπ.restrictPreimage S).isLocalHomeomorph
  have h : IsClosed (pathComponent (⟨a, ha⟩ : ↥(π ⁻¹' S))) := IsClosed.pathComponent _
  convert (hS.preimage hπ.continuous).isClosedEmbedding_subtypeVal.isClosedMap _ h using 1
  ext y
  constructor
  · rintro ⟨η, hη⟩
    exact ⟨⟨y, η.target ▸ hη 1⟩, ⟨⟨⟨fun t => ⟨η t, hη t⟩, η.continuous.subtype_mk _⟩,
      Subtype.ext η.source, Subtype.ext η.target⟩⟩, rfl⟩
  · rintro ⟨w, ⟨η⟩, rfl⟩
    exact ⟨η.map continuous_subtype_val, fun t => (η t).2⟩

/-- The lifted points of a surface in a set pushed into a part lie on one sheet over the surface
when the paths of the set between them are homotopic into the surface; the group of the sheet
is that of the covering when that of the surface injects. -/
theorem exists_sheet {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {π : X → M}
    (hπ : IsCoveringMap π) {S P K : Set M} (hS : IsClosed S) [LocallyPathConnectedSpace S]
    (hSinj : IsPi1Injective S) {G : M → X} (hG : ContinuousOn G K) (hπG : ∀ z ∈ K, π (G z) = z)
    (hsurj : ∀ x ∈ G '' P, ∀ y ∈ G '' P, ∀ Γ : Path x y,
      ∃ Γ' : Path x y, (∀ t, Γ' t ∈ G '' P) ∧ Γ.Homotopic Γ')
    {Φ : I × M → M} (hΦ : ContinuousOn Φ (univ ×ˢ K)) (hΦK : ∀ s, ∀ x ∈ K, Φ (s, x) ∈ K)
    (hΦ0 : ∀ x, Φ (0, x) = x) (hΦ1 : ∀ x ∈ K, Φ (1, x) ∈ P) (hPK : P ⊆ K)
    (hPc : IsPathConnected P)
    (hpaths : ∀ z ∈ K ∩ S, ∀ z' ∈ K ∩ S, ∀ θ : Path z z', (∀ t, θ t ∈ K) →
      ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η)
    {z₁ : M} (hz₁ : z₁ ∈ K ∩ S) :
    ∃ A : Set X, IsClosed A ∧ IsPathConnected A ∧ A ⊆ π ⁻¹' S ∧
      (∀ z ∈ K ∩ S, G z ∈ A) ∧ (∀ x ∈ A, ∀ y, JoinedIn (π ⁻¹' S) x y → y ∈ A) ∧
      ∃ ha : G z₁ ∈ A, Bijective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨G z₁, ha⟩) := by
  set L := π ⁻¹' S
  set a : X := G z₁
  have haL : a ∈ L := show π (G z₁) ∈ S by rw [hπG z₁ hz₁.1]; exact hz₁.2
  set A := pathComponentIn L a
  -- a path between lifted points is one in the lifted set
  have hlift : ∀ z ∈ K, ∀ z' ∈ K, ∃ τ : Path (G z) (G z'), ∃ θ : Path z z',
      (∀ t, θ t ∈ K) ∧ ∀ t, τ t = G (θ t) := fun z hz z' hz' => by
    obtain ⟨w, hw⟩ := hPc.joinedIn _ (hΦ1 z hz) _ (hΦ1 z' hz')
    have track : ∀ z ∈ K, ∃ θ : Path z (Φ (1, z)), ∀ t, θ t ∈ K := fun z hz =>
      ⟨⟨⟨fun s => Φ (s, z), hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hz⟩⟩, hΦ0 z, rfl⟩,
        fun s => hΦK s z hz⟩
    obtain ⟨θ₁, h₁⟩ := track z hz
    obtain ⟨θ₂, h₂⟩ := track z' hz'
    let θ := (θ₁.trans w).trans θ₂.symm
    have hθ : ∀ t, θ t ∈ K := fun t => by
      simp only [θ, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [h₁ _, hPK (hw _), h₂ _]
    exact ⟨⟨⟨fun t => G (θ t), hG.comp_continuous θ.continuous hθ⟩, by simp, by simp⟩, θ, hθ,
      fun t => rfl⟩
  have hhom : ∀ z ∈ K ∩ S, ∀ z' ∈ K ∩ S, ∀ (τ : Path (G z) (G z')) (θ : Path z z'),
      (∀ t, θ t ∈ K) → (∀ t, τ t = G (θ t)) →
      ∃ τ' : Path (G z) (G z'), (∀ t, τ' t ∈ L) ∧ τ.Homotopic τ' := fun z hz z' hz' τ θ hθ hτ => by
    obtain ⟨η, hη, hh⟩ := hpaths z hz z' hz' θ hθ
    obtain ⟨τ', hτ', h⟩ := hπ.exists_path_homotopic_preimage τ
      (η.cast (hπG z hz.1) (hπG z' hz'.1)) hη (by
        convert hh.pathCast (hπG z hz.1) (hπG z' hz'.1) using 1
        exact Path.ext (funext fun t => by simp [hτ, hπG _ (hθ t)]))
    exact ⟨τ', hτ', h⟩
  have hinA : ∀ {y} (τ : Path a y), (∀ t, τ t ∈ L) → ∀ t, τ t ∈ A := fun τ hτ t => by
    refine ⟨(τ.subpath 0 t).cast τ.source.symm rfl, fun u => ?_⟩
    obtain ⟨v, -, hv⟩ := (Path.range_subpath τ 0 t) ▸ mem_range_self (f := τ.subpath 0 t) u
    exact (hv ▸ hτ v :)
  have hrimA : ∀ z ∈ K ∩ S, G z ∈ A := fun z hz => by
    obtain ⟨τ, θ, hθ, hτ⟩ := hlift z₁ hz₁.1 z hz.1
    obtain ⟨τ', hτ', -⟩ := hhom z₁ hz₁ z hz τ θ hθ hτ
    exact ⟨τ', hτ'⟩
  have haA : a ∈ A := mem_pathComponentIn_self haL
  have hApc : IsPathConnected A := isPathConnected_pathComponentIn haL
  -- loops at the base point come from the sheet
  have hsurjA : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨a, haA⟩) := fun γ => by
    obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    set y₁ := Φ (1, z₁)
    have hy₁ : y₁ ∈ P := hΦ1 z₁ hz₁.1
    let θ₁ : Path z₁ y₁ := ⟨⟨fun s => Φ (s, z₁),
      hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hz₁.1⟩⟩, hΦ0 z₁, rfl⟩
    let τ₁ : Path a (G y₁) := ⟨⟨fun s => G (θ₁ s), hG.comp_continuous θ₁.continuous
      fun s => hΦK s z₁ hz₁.1⟩, by simp [a], by simp⟩
    obtain ⟨Λ, hΛ, hΛh⟩ := hsurj _ (mem_image_of_mem G hy₁) _ (mem_image_of_mem G hy₁)
      ((τ₁.symm.trans Γ).trans τ₁)
    set τ : Path a a := (τ₁.trans Λ).trans τ₁.symm
    have hτK : ∀ t, τ t ∈ G '' K := fun t => by
      simp only [τ, Path.trans_apply, Path.symm_apply]
      split_ifs
      exacts [⟨_, hΦK _ z₁ hz₁.1, rfl⟩, image_mono hPK (hΛ _), ⟨_, hΦK _ z₁ hz₁.1, rfl⟩]
    have hmem : ∀ t, π (τ t) ∈ K ∧ τ t = G (π (τ t)) := fun t => by
      obtain ⟨z, hz, e⟩ := hτK t
      rw [← e, hπG z hz]
      exact ⟨hz, rfl⟩
    obtain ⟨τ', hτ', hh⟩ := hhom z₁ hz₁ z₁ hz₁ τ
      ((τ.map hπ.continuous).cast (hπG z₁ hz₁.1).symm (hπG z₁ hz₁.1).symm)
      (fun t => (hmem t).1) fun t => (hmem t).2
    refine ⟨FundamentalGroup.fromPath (qmk
      ⟨⟨fun t => ⟨τ' t, hinA τ' hτ' t⟩, τ'.continuous.subtype_mk _⟩, Subtype.ext τ'.source,
        Subtype.ext τ'.target⟩), ?_⟩
    show qmk τ' = qmk Γ
    rw [← Path.Homotopic.Quotient.eq.2 hh]
    simp only [τ, Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.eq.2 hΛh,
      Path.Homotopic.Quotient.mk_symm]
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  exact ⟨A, isClosed_pathComponentIn_preimage hπ hS haL, hApc, pathComponentIn_subset, hrimA,
    fun x hx y hy => hx.trans hy, haA, injective_map_pathComponentIn hπ hSinj haL, hsurjA⟩

end Canon

end
