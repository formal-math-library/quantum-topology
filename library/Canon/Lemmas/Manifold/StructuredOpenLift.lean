import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding
import Canon.Lemmas.Manifold.StructuredSiteManifolds
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Open embeddings in a site of structured manifolds

Open embeddings compose, are monomorphisms, can be cancelled and have base changes along every
morphism, which are again open embeddings. The embedding functor carries open embeddings of
manifolds to open embeddings: smooth maps which agree on an open set have the same restriction to
its lift, and an open embedding of manifolds has a smooth left inverse near each of its points, so
that, the topology being subcanonical, the comparison with the lift is invertible.
-/

open CategoryTheory Limits Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

open SmallSmoothManifoldCat.Sanity

/-- Near each of its points an open embedding of manifolds has a smooth left inverse defined on
the whole target. -/
theorem exists_leftInverse_near {N M : SmallSmoothManifoldCat} (f : N ⟶ M)
    (hf : IsSmoothOpenEmbedding f) (x : N) :
    ∃ (r : M ⟶ N) (O : Opens N), x ∈ O ∧ ∀ y ∈ O, r (f y) = y := by
  let c := chartAt (EuclideanSpace ℝ (Fin N.dim)) x
  have hx : x ∈ c.source := mem_chart_source _ x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 c.open_target (c x) (c.map_source hx)
  have hN' : c.source ∩ c ⁻¹' Metric.ball (c x) ε ∈ 𝓝 x :=
    (c.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hx, Metric.mem_ball_self hε⟩
  obtain ⟨φ, -, hφ⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 N.dim) x).mem_iff).1 hN'
  let g : N → EuclideanSpace ℝ (Fin N.dim) := fun y => φ y • (c y - c x)
  have hg : ContMDiff (𝓡 N.dim) (𝓡 N.dim) ∞ g :=
    φ.contMDiff_smul ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_chart)
  have hg0 : ∀ y, y ∉ tsupport φ → g y = 0 := fun y hy => by
    simp [g, image_eq_zero_of_notMem_tsupport hy]
  have hclosed : IsClosed (f '' tsupport φ) :=
    (φ.hasCompactSupport.isCompact.image f.contMDiff.continuous).isClosed
  let G : M → EuclideanSpace ℝ (Fin N.dim) := Function.extend f g (fun _ => 0)
  have hG : ∀ y, G (f y) = g y := fun y => hf.1.injective.extend_apply g _ y
  have hG0 : ∀ m, m ∉ f '' tsupport φ → G m = 0 := fun m hm => by
    by_cases h : ∃ y, f y = m
    · obtain ⟨y, rfl⟩ := h
      rw [hG]
      exact hg0 y fun hy => hm ⟨y, hy, rfl⟩
    · exact Function.extend_apply' g _ m h
  have hGs : ContMDiff (𝓡 M.dim) (𝓡 N.dim) ∞ G := fun m => by
    by_cases h : m ∈ f '' tsupport φ
    · obtain ⟨y, -, rfl⟩ := h
      have loc := hf.2 y
      refine (hg.contMDiffAt.comp (f y) loc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [loc.localInverse_open_source.mem_nhds loc.localInverse_mem_source] with z hz
      rw [Function.comp_apply, ← hG (loc.localInverse z), loc.localInverse_right_inv hz]
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (hclosed.isOpen_compl.mem_nhds h) fun z hz => hG0 z hz)
  have hmem : ∀ m, c x + G m ∈ c.target := fun m => by
    by_cases h : ∃ y, y ∈ tsupport φ ∧ f y = m
    · obtain ⟨y, hy, rfl⟩ := h
      refine hball ?_
      rw [hG, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg φ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) φ.le_one)
        (by simpa [dist_eq_norm] using (hφ hy).2)
    · rw [hG0 m (fun ⟨y, hy, e⟩ => h ⟨y, hy, e⟩), add_zero]
      exact c.map_source hx
  have hr : ContMDiff (𝓡 M.dim) (𝓡 N.dim) ∞ fun m => c.symm (c x + G m) :=
    contMDiffOn_chart_symm.comp_contMDiff ((contDiff_const.add contDiff_id).contMDiff.comp hGs) hmem
  refine ⟨⟨_, hr⟩, ⟨interior ({y | φ y = 1} ∩ c.source), isOpen_interior⟩,
    mem_interior_iff_mem_nhds.2 (Filter.inter_mem φ.eventuallyEq_one
      (c.open_source.mem_nhds hx)), fun y hy => ?_⟩
  have hy' : y ∈ interior ({y | φ y = 1} ∩ c.source) := hy
  obtain ⟨h1, h2⟩ := interior_subset hy'
  change c.symm (c x + G (f y)) = y
  rw [hG]
  have h1' : φ y = 1 := h1
  simp [g, h1', c.left_inv h2]

namespace StructuredSite

variable {S : StructuredSite}

/-- The composite of two open embeddings is an open embedding. -/
theorem openEmbedding_comp {X Y Z : S.Obj} {g : X ⟶ Y} {f : Y ⟶ Z}
    (hg : IsStructuredOpenEmbedding S.reduction g) (hf : IsStructuredOpenEmbedding S.reduction f) :
    IsStructuredOpenEmbedding S.reduction (g ≫ f) := by
  have := hg.1
  have := hf.1
  refine ⟨?_, ?_⟩
  · rw [S.reduction.map_comp]
    infer_instance
  · rw [S.reduction.map_comp]
    exact isOpenEmbedding_comp hf.2 hg.2

/-- Identities are open embeddings. -/
theorem openEmbedding_id (X : S.Obj) : IsStructuredOpenEmbedding S.reduction (𝟙 X) :=
  isStructuredOpenEmbedding_of_iso _ _

/-- The reduction of a composite, evaluated at a point. -/
theorem map_comp_apply {X Y Z : S.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) (x : S.reduction.obj X) :
    S.reduction.map (f ≫ g) x = S.reduction.map g (S.reduction.map f x) := by
  rw [S.reduction.map_comp]
  rfl

/-- The reduction of an identity, evaluated at a point. -/
theorem map_id_apply {X : S.Obj} (x : S.reduction.obj X) : S.reduction.map (𝟙 X) x = x := by
  rw [S.reduction.map_id]
  rfl

/-- An open embedding is a monomorphism. -/
theorem openEmbedding_mono {X Y : S.Obj} {f : X ⟶ Y}
    (hf : IsStructuredOpenEmbedding S.reduction f) : Mono f := by
  have := hf.1
  refine ⟨fun {W} a b hab => ?_⟩
  have hred : S.reduction.map a = S.reduction.map b := by
    refine ContMDiffMap.ext fun x => hf.2.1.injective ?_
    rw [← map_comp_apply, ← map_comp_apply, hab]
  have : S.reduction.IsHomLift (S.reduction.map a) b := hred ▸ IsHomLift.map S.reduction b
  exact Functor.IsStronglyCartesian.ext S.reduction (S.reduction.map f) f (S.reduction.map a) hab

/-- A morphism whose reduction takes its values in the range of an open embedding factors through
the open embedding. -/
theorem openEmbedding_exists_lift {T Z X : S.Obj} {a : Z ⟶ X}
    (ha : IsStructuredOpenEmbedding S.reduction a) (f : T ⟶ X)
    (hf : ∀ w, S.reduction.map f w ∈ Set.range (S.reduction.map a)) :
    ∃ k : T ⟶ Z, k ≫ a = f := by
  obtain ⟨m, hm⟩ := exists_factor ha.2 (S.reduction.map f) hf
  have := ha.1
  exact ⟨Functor.IsStronglyCartesian.map S.reduction (S.reduction.map a) a hm.symm f,
    Functor.IsStronglyCartesian.fac S.reduction (S.reduction.map a) a hm.symm f⟩

/-- The factorisation of a morphism through an open embedding containing its values. -/
def openLift {T Z X : S.Obj} {a : Z ⟶ X} (ha : IsStructuredOpenEmbedding S.reduction a)
    (f : T ⟶ X) (hf : ∀ w, S.reduction.map f w ∈ Set.range (S.reduction.map a)) : T ⟶ Z :=
  (openEmbedding_exists_lift ha f hf).choose

/-- The factorisation composed with the open embedding is the morphism. -/
@[reassoc (attr := simp)]
theorem openLift_comp {T Z X : S.Obj} {a : Z ⟶ X}
    (ha : IsStructuredOpenEmbedding S.reduction a) (f : T ⟶ X)
    (hf : ∀ w, S.reduction.map f w ∈ Set.range (S.reduction.map a)) :
    openLift ha f hf ≫ a = f :=
  (openEmbedding_exists_lift ha f hf).choose_spec

/-- An open embedding of manifolds with a given range is an open embedding after cancelling an
open embedding on the right. -/
theorem isSmoothOpenEmbedding_of_comp {A B C : SmallSmoothManifoldCat} {h : A ⟶ B} {l : B ⟶ C}
    (hhl : IsSmoothOpenEmbedding (h ≫ l)) (hl : IsSmoothOpenEmbedding l) :
    IsSmoothOpenEmbedding h := by
  refine ⟨IsOpenEmbedding.of_comp h hl.1 hhl.1, fun a => ?_⟩
  let V : Opens B := ⟨Set.range h, (IsOpenEmbedding.of_comp h hl.1 hhl.1).isOpen_range⟩
  obtain ⟨ψ, hψ⟩ := exists_factor hhl (subIncl B V ≫ l) fun v => by
    obtain ⟨w, hw⟩ := (subDiffeo B V v).2
    exact ⟨w, congrArg l hw⟩
  have hψh : ψ ≫ h = subIncl B V := by
    refine ContMDiffMap.ext fun v => hl.1.injective ?_
    exact congrArg (fun k : subObj B V ⟶ C => k v) hψ
  let σ : A ⟶ subObj B V :=
    (exists_factor (subIncl_isOpenEmbedding B V) h fun w => mem_range_subIncl B V ⟨w, rfl⟩).choose
  have hσ : σ ≫ subIncl B V = h :=
    (exists_factor (subIncl_isOpenEmbedding B V) h fun w => mem_range_subIncl B V ⟨w, rfl⟩).choose_spec
  have h1 : σ ≫ ψ = 𝟙 A := ContMDiffMap.ext fun w => hhl.1.injective (by
    have e := congrArg (fun k : subObj B V ⟶ C => k (σ w)) hψ
    have e' := congrArg (fun k : A ⟶ B => l (k w)) hσ
    exact e.trans e')
  have h2 : ψ ≫ σ = 𝟙 _ := ContMDiffMap.ext fun v =>
    (subIncl_isOpenEmbedding B V).1.injective (by
      have e := congrArg (fun k : subObj B V ⟶ B => k v) hψh
      have e' := congrArg (fun k : A ⟶ B => k (ψ v)) hσ
      exact e'.trans e)
  have : IsIso σ := ⟨ψ, h1, h2⟩
  rw [← hσ]
  exact (isOpenEmbedding_comp (subIncl_isOpenEmbedding B V)
    (isSmoothOpenEmbedding_of_iso σ)).2 a

/-- If a composite and its second factor are open embeddings, so is the first factor. -/
theorem openEmbedding_of_comp {X Y Z : S.Obj} {h : X ⟶ Y} {l : Y ⟶ Z}
    (hhl : IsStructuredOpenEmbedding S.reduction (h ≫ l))
    (hl : IsStructuredOpenEmbedding S.reduction l) :
    IsStructuredOpenEmbedding S.reduction h := by
  have := hl.1
  have h1 := hhl.1
  have h2 := hhl.2
  rw [S.reduction.map_comp] at h1 h2
  exact ⟨Functor.IsStronglyCartesian.of_comp (p := S.reduction) (f := S.reduction.map h)
    (g := S.reduction.map l) (φ := h) (ψ := l), isSmoothOpenEmbedding_of_comp h2 hl.2⟩

/-- Every open subset of the reduction of an object is the range of an open embedding into it. -/
theorem exists_openEmbedding_range (X : S.Obj) (U : Opens (S.reduction.obj X)) :
    ∃ (Y : S.Obj) (f : Y ⟶ X), IsStructuredOpenEmbedding S.reduction f ∧
      Set.range (S.reduction.map f) = U := by
  have key : ∀ {V : SmallSmoothManifoldCat} (g : V ⟶ S.reduction.obj X),
      IsSmoothOpenEmbedding g → ∃ (Y : S.Obj) (f : Y ⟶ X),
        IsStructuredOpenEmbedding S.reduction f ∧
          Set.range (S.reduction.map f) = Set.range g := by
    intro V g hg
    obtain ⟨Y, f, hf⟩ := S.exists_isStronglyCartesian X g hg
    have := hf
    obtain rfl := IsHomLift.domain_eq S.reduction g f
    have e : S.reduction.map f = g := by
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
        IsHomLift.fac' S.reduction g f
    subst e
    exact ⟨Y, f, ⟨hf, hg⟩, rfl⟩
  obtain ⟨Y, f, hf, hr⟩ := key _ (subIncl_isOpenEmbedding _ U)
  refine ⟨Y, f, hf, hr.trans (Set.ext fun x => ⟨?_, fun hx => mem_range_subIncl _ U hx⟩)⟩
  rintro ⟨y, rfl⟩
  exact (subDiffeo _ U y).2

/-- The object of an open subset of the reduction of an object. -/
def openObj (X : S.Obj) (U : Opens (S.reduction.obj X)) : S.Obj :=
  (exists_openEmbedding_range X U).choose

/-- The inclusion of the object of an open subset. -/
def openIncl (X : S.Obj) (U : Opens (S.reduction.obj X)) : openObj X U ⟶ X :=
  (exists_openEmbedding_range X U).choose_spec.choose

/-- The inclusion of the object of an open subset is an open embedding. -/
theorem openEmbedding_openIncl (X : S.Obj) (U : Opens (S.reduction.obj X)) :
    IsStructuredOpenEmbedding S.reduction (openIncl X U) :=
  (exists_openEmbedding_range X U).choose_spec.choose_spec.1

/-- The inclusion of the object of an open subset has that subset as range. -/
theorem range_openIncl (X : S.Obj) (U : Opens (S.reduction.obj X)) :
    Set.range (S.reduction.map (openIncl X U)) = U :=
  (exists_openEmbedding_range X U).choose_spec.choose_spec.2

/-- An open embedding has a base change along every morphism: the object of the preimage of its
range. -/
theorem exists_isPullback_openEmbedding {A X T : S.Obj} {a : A ⟶ X}
    (ha : IsStructuredOpenEmbedding S.reduction a) (k : T ⟶ X) :
    ∃ (P : S.Obj) (p : P ⟶ T) (q : P ⟶ A), IsStructuredOpenEmbedding S.reduction p ∧
      IsPullback q p a k ∧
      Set.range (S.reduction.map p) = S.reduction.map k ⁻¹' Set.range (S.reduction.map a) := by
  let U : Opens (S.reduction.obj T) := ⟨S.reduction.map k ⁻¹' Set.range (S.reduction.map a),
    ha.2.1.isOpen_range.preimage (S.reduction.map k).contMDiff.continuous⟩
  have hmem : ∀ w, S.reduction.map (openIncl T U ≫ k) w ∈ Set.range (S.reduction.map a) := by
    intro w
    rw [map_comp_apply]
    have h : S.reduction.map (openIncl T U) w ∈ (U : Set (S.reduction.obj T)) :=
      range_openIncl T U ▸ ⟨w, rfl⟩
    exact h
  refine ⟨_, openIncl T U, openLift ha _ hmem, openEmbedding_openIncl T U, ?_, range_openIncl T U⟩
  have := openEmbedding_mono ha
  have := openEmbedding_mono (openEmbedding_openIncl T U)
  have hs : ∀ s : PullbackCone a k,
      ∀ w, S.reduction.map s.snd w ∈ Set.range (S.reduction.map (openIncl T U)) := fun s w => by
    rw [range_openIncl]
    change S.reduction.map k (S.reduction.map s.snd w) ∈ Set.range (S.reduction.map a)
    rw [← map_comp_apply, ← s.condition, map_comp_apply]
    exact ⟨_, rfl⟩
  refine IsPullback.of_isLimit' ⟨openLift_comp ha _ hmem⟩
    (PullbackCone.IsLimit.mk _ (fun s => openLift (openEmbedding_openIncl T U) s.snd (hs s))
      (fun s => ?_) (fun s => openLift_comp _ _ _) fun s m _ hm => ?_)
  · rw [← cancel_mono a, Category.assoc, openLift_comp ha _ hmem, openLift_comp_assoc,
      s.condition]
  · rw [← cancel_mono (openIncl T U), openLift_comp]
    exact hm

/-- A base change of an open embedding is an open embedding. -/
theorem openEmbedding_of_isPullback {P A X T : S.Obj} {p : P ⟶ T} {q : P ⟶ A} {a : A ⟶ X}
    {k : T ⟶ X} (h : IsPullback q p a k) (ha : IsStructuredOpenEmbedding S.reduction a) :
    IsStructuredOpenEmbedding S.reduction p := by
  obtain ⟨P', p', q', hp', h', -⟩ := exists_isPullback_openEmbedding ha k
  rw [← h.isoIsPullback_hom_snd _ _ h']
  exact openEmbedding_comp (isStructuredOpenEmbedding_of_iso _ _) hp'

/-- The range of a base change of an open embedding is the preimage of its range. -/
theorem range_of_isPullback {P A X T : S.Obj} {p : P ⟶ T} {q : P ⟶ A} {a : A ⟶ X}
    {k : T ⟶ X} (h : IsPullback q p a k) (ha : IsStructuredOpenEmbedding S.reduction a) :
    Set.range (S.reduction.map p) = S.reduction.map k ⁻¹' Set.range (S.reduction.map a) := by
  obtain ⟨P', p', q', hp', h', hr⟩ := exists_isPullback_openEmbedding ha k
  rw [← hr, ← h.isoIsPullback_hom_snd _ _ h']
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_comp_apply]
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨S.reduction.map (h.isoIsPullback _ _ h').inv y, ?_⟩
    rw [← map_comp_apply, Iso.inv_hom_id_assoc]

/-! ### The embedding functor -/

/-- A family of open embeddings which covers is a covering family. -/
theorem generate_mem_topology_of_openEmbeddings {X : S.Obj} (R : Presieve X)
    (hR : ∀ ⦃Y⦄ (f : Y ⟶ X), R f → IsStructuredOpenEmbedding S.reduction f)
    (hX : ∀ x : S.reduction.obj X, ∃ (Y : S.Obj) (f : Y ⟶ X),
      R f ∧ x ∈ Set.range (S.reduction.map f)) :
    Sieve.generate R ∈ S.topology X := by
  refine (S.generate_mem_topology_iff R).2 (Precoverage.generate_mem_toGrothendieck ⟨?_, ?_⟩)
  · rintro N g ⟨hf⟩
    exact (hR _ hf).2
  · intro x
    obtain ⟨Y, f, hf, hx⟩ := hX x
    exact ⟨_, _, Presieve.map.of hf, hx⟩

/-- A morphism with invertible reduction is an epimorphism. -/
theorem epi_of_isIso_map {X Y : S.Obj} (f : Y ⟶ X) [IsIso (S.reduction.map f)] : Epi f := by
  have hcov : Sieve.generate (Presieve.singleton f) ∈ S.topology X := by
    rw [S.generate_mem_topology_iff]
    refine openCoverTopology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp ?_)
    exact ⟨_, inv (S.reduction.map f), S.reduction.map f,
      Presieve.map.of Presieve.singleton.mk, IsIso.inv_hom_id _⟩
  refine ⟨fun {Z} a b hab => ?_⟩
  have hsheaf : Presieve.IsSheaf S.topology (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Z)
  refine (hsheaf _ hcov).isSeparatedFor.ext ?_
  rintro W g ⟨V, k, m, ⟨⟩, rfl⟩
  change (k ≫ f) ≫ a = (k ≫ f) ≫ b
  rw [Category.assoc, Category.assoc, hab]

/-- The identification of the reduction of an embedded manifold with the manifold. -/
def unit (S : StructuredSite) (M : SmallSmoothManifoldCat) :
    S.reduction.obj (S.embedding.obj M) ≅ M :=
  eqToIso (S.reduction_embedding_obj M)

/-- The reduction of an embedded map is the map, up to the identification. -/
theorem map_map_unit {N M : SmallSmoothManifoldCat} (f : N ⟶ M) :
    S.reduction.map (S.embedding.map f) ≫ (unit S M).hom = (unit S N).hom ≫ f := by
  have h := Functor.congr_hom S.embedding_comp_reduction f
  simp only [Functor.comp_map, Functor.id_map] at h
  simp [unit, h]

/-- The reduction of an embedded map, evaluated at a point. -/
theorem unit_map_apply {N M : SmallSmoothManifoldCat} (f : N ⟶ M)
    (x : S.reduction.obj (S.embedding.obj N)) :
    (unit S M).hom (S.reduction.map (S.embedding.map f) x) = f ((unit S N).hom x) :=
  congrArg (fun k : S.reduction.obj (S.embedding.obj N) ⟶ M => k x) (map_map_unit f)

/-- The identification of the reduction of an embedded manifold is injective. -/
theorem unit_injective (M : SmallSmoothManifoldCat) :
    Function.Injective (unit S M).hom :=
  (isSmoothOpenEmbedding_of_iso (unit S M).hom).1.injective

/-- The identification of the reduction of an embedded manifold is surjective. -/
theorem unit_surjective (M : SmallSmoothManifoldCat) :
    Function.Surjective (unit S M).hom := fun y =>
  ⟨(unit S M).inv y,
    congrArg (fun k : M ⟶ M => k y) (unit S M).inv_hom_id⟩

/-- The reduction of an embedded open embedding is an open embedding. -/
theorem isSmoothOpenEmbedding_map_map {N M : SmallSmoothManifoldCat} {f : N ⟶ M}
    (hf : IsSmoothOpenEmbedding f) :
    IsSmoothOpenEmbedding (S.reduction.map (S.embedding.map f)) := by
  have e : S.reduction.map (S.embedding.map f) = (unit S N).hom ≫ f ≫ (unit S M).inv := by
    rw [← Category.assoc, ← map_map_unit, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact isOpenEmbedding_comp (isOpenEmbedding_comp (isSmoothOpenEmbedding_of_iso _) hf)
    (isSmoothOpenEmbedding_of_iso _)

/-- The comparison of an embedded open submanifold with the lift of its range is an epimorphism:
its reduction is invertible. -/
theorem exists_epi_comparison {N M : SmallSmoothManifoldCat} {f : N ⟶ M}
    (hf : IsSmoothOpenEmbedding f) :
    ∃ (L : S.Obj) (j : L ⟶ S.embedding.obj M) (v : S.embedding.obj N ⟶ L),
      IsStructuredOpenEmbedding S.reduction j ∧ v ≫ j = S.embedding.map f ∧ Epi v ∧
      Set.range (S.reduction.map j) = Set.range (S.reduction.map (S.embedding.map f)) := by
  have hf' := isSmoothOpenEmbedding_map_map (S := S) hf
  let U : Opens (S.reduction.obj (S.embedding.obj M)) :=
    ⟨Set.range (S.reduction.map (S.embedding.map f)), hf'.1.isOpen_range⟩
  have hr : Set.range (S.reduction.map (openIncl (S.embedding.obj M) U)) =
      Set.range (S.reduction.map (S.embedding.map f)) := range_openIncl _ U
  have hmem : ∀ w, S.reduction.map (S.embedding.map f) w ∈
      Set.range (S.reduction.map (openIncl (S.embedding.obj M) U)) := fun w => hr ▸ ⟨w, rfl⟩
  have hj := openEmbedding_openIncl (S.embedding.obj M) U
  refine ⟨_, openIncl _ U, openLift hj _ hmem, hj, openLift_comp hj _ hmem, ?_, hr⟩
  have hvj : S.reduction.map (openLift hj _ hmem) ≫ S.reduction.map (openIncl _ U) =
      S.reduction.map (S.embedding.map f) := by
    rw [← S.reduction.map_comp, openLift_comp]
  obtain ⟨m, hm⟩ := exists_factor hf' (S.reduction.map (openIncl (S.embedding.obj M) U))
    fun w => hr ▸ ⟨w, rfl⟩
  have : IsIso (S.reduction.map (openLift hj _ hmem)) := by
    refine ⟨m, ?_, ?_⟩
    · refine ContMDiffMap.ext fun x => hf'.1.injective ?_
      exact (congrArg (fun k : S.reduction.obj (openObj _ U) ⟶ _ =>
        k (S.reduction.map (openLift hj _ hmem) x)) hm).trans
        (congrArg (fun k : S.reduction.obj (S.embedding.obj N) ⟶ _ => k x) hvj)
    · refine ContMDiffMap.ext fun x => hj.2.1.injective ?_
      exact (congrArg (fun k : S.reduction.obj (S.embedding.obj N) ⟶ _ => k (m x)) hvj).trans
        (congrArg (fun k : S.reduction.obj (openObj _ U) ⟶ _ => k x) hm)
  exact epi_of_isIso_map _

/-- Embedded maps that agree on an open set have the same composites with the morphisms into
that set. -/
theorem comp_embedding_map_eq {M Z : SmallSmoothManifoldCat} {g₁ g₂ : M ⟶ Z} {O : Opens M}
    (h : ∀ y ∈ O, g₁ y = g₂ y) {T : S.Obj} (k : T ⟶ S.embedding.obj M)
    (hk : ∀ w, (unit S M).hom (S.reduction.map k w) ∈ O) :
    k ≫ S.embedding.map g₁ = k ≫ S.embedding.map g₂ := by
  obtain ⟨L, j, v, hj, hvj, hv, hr⟩ :=
    exists_epi_comparison (S := S) (subIncl_isOpenEmbedding M O)
  have hkm : ∀ w, S.reduction.map k w ∈ Set.range (S.reduction.map j) := fun w => by
    obtain ⟨p, hp⟩ := mem_range_subIncl M O (hk w)
    obtain ⟨p', rfl⟩ := unit_surjective (S := S) (subObj M O) p
    refine hr ▸ ⟨p', unit_injective M ?_⟩
    rw [unit_map_apply]
    exact hp
  have e : subIncl M O ≫ g₁ = subIncl M O ≫ g₂ :=
    ContMDiffMap.ext fun p => h _ (subDiffeo M O p).2
  have : j ≫ S.embedding.map g₁ = j ≫ S.embedding.map g₂ := by
    rw [← cancel_epi v, ← Category.assoc, hvj, ← Category.assoc, hvj, ← Functor.map_comp,
      ← Functor.map_comp, e]
  rw [← openLift_comp hj k hkm, Category.assoc, Category.assoc, this]

/-- The embedding functor carries open embeddings of manifolds to open embeddings. -/
theorem openEmbedding_embedding_map {N M : SmallSmoothManifoldCat} {f : N ⟶ M}
    (hf : IsSmoothOpenEmbedding f) :
    IsStructuredOpenEmbedding S.reduction (S.embedding.map f) := by
  obtain ⟨L, j, v, hj, hvj, hv, hr⟩ := exists_epi_comparison (S := S) hf
  choose r O hxO hrO using exists_leftInverse_near f hf
  -- the open subset of the reduction of `L` over `f '' O x`
  let P : N → Opens (S.reduction.obj L) := fun x =>
    ⟨(fun w => (unit S M).hom (S.reduction.map j w)) ⁻¹' (f '' (O x)),
      (hf.1.isOpenMap _ (O x).isOpen).preimage ((unit S M).hom.contMDiff.continuous.comp
        (S.reduction.map j).contMDiff.continuous)⟩
  let R : Presieve L := fun {W} (w : W ⟶ L) => IsStructuredOpenEmbedding S.reduction w ∧
    ∃ x, ∀ t, S.reduction.map w t ∈ P x
  have hcov : Sieve.generate R ∈ S.topology L := by
    refine generate_mem_topology_of_openEmbeddings R (fun _ _ h => h.1) fun l => ?_
    obtain ⟨y, hy⟩ : S.reduction.map j l ∈ Set.range (S.reduction.map (S.embedding.map f)) :=
      hr ▸ ⟨l, rfl⟩
    have hl : l ∈ P ((unit S N).hom y) :=
      ⟨_, hxO _, by rw [← unit_map_apply, hy]⟩
    refine ⟨_, openIncl L (P ((unit S N).hom y)), ⟨openEmbedding_openIncl _ _, (unit S N).hom y,
      fun t => ?_⟩,
      ?_⟩
    · exact (range_openIncl L (P ((unit S N).hom y))).subset ⟨t, rfl⟩
    · rw [range_openIncl]
      exact hl
  -- the candidates for the inverse on the pieces
  have agree : ∀ (T : S.Obj) (t : T ⟶ L) (x x' : N), (∀ p, S.reduction.map t p ∈ P x) →
      (∀ p, S.reduction.map t p ∈ P x') →
      t ≫ j ≫ S.embedding.map (r x) = t ≫ j ≫ S.embedding.map (r x') := by
    intro T t x x' hx hx'
    rw [← Category.assoc, ← Category.assoc]
    refine comp_embedding_map_eq (g₁ := r x) (g₂ := r x')
      (O := ⟨f '' (O x ∩ O x'), hf.1.isOpenMap _ ((O x).isOpen.inter (O x').isOpen)⟩) ?_ _ ?_
    · rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      rw [hrO x y hy, hrO x' y hy']
    · intro p
      rw [map_comp_apply]
      obtain ⟨y, hy, e⟩ := hx p
      obtain ⟨y', hy', e'⟩ := hx' p
      exact ⟨y, ⟨hy, (hf.1.injective (e'.trans e.symm)) ▸ hy'⟩, e⟩
  let fam : Presieve.FamilyOfElements (yoneda.obj (S.embedding.obj N)) R :=
    fun {W} w hw => w ≫ j ≫ S.embedding.map (r hw.2.choose)
  have hfam : fam.Compatible := by
    intro W₁ W₂ T g₁ g₂ w₁ w₂ hw₁ hw₂ e
    change g₁ ≫ w₁ ≫ j ≫ S.embedding.map (r hw₁.2.choose) =
      g₂ ≫ w₂ ≫ j ≫ S.embedding.map (r hw₂.2.choose)
    rw [← Category.assoc g₁, ← Category.assoc g₂, ← e]
    refine agree T (g₁ ≫ w₁) _ _ (fun p => ?_) fun p => ?_
    · rw [map_comp_apply]
      exact hw₁.2.choose_spec _
    · rw [e, map_comp_apply]
      exact hw₂.2.choose_spec _
  have hsheaf : Presieve.IsSheaf S.topology (yoneda.obj (S.embedding.obj N)) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hR : Presieve.IsSheafFor (yoneda.obj (S.embedding.obj N)) R :=
    Presieve.isSheafFor_iff_generate R |>.2 (hsheaf _ hcov)
  let s : L ⟶ S.embedding.obj N := hR.amalgamate fam hfam
  have hs : ∀ {W : S.Obj} (w : W ⟶ L) (hw : R w),
      w ≫ s = w ≫ j ≫ S.embedding.map (r hw.2.choose) := fun {W} w hw =>
    hR.valid_glue hfam w hw
  have h1 : v ≫ s = 𝟙 (S.embedding.obj N) := by
    let R' : Presieve (S.embedding.obj N) := fun {W} (a : W ⟶ S.embedding.obj N) =>
      IsStructuredOpenEmbedding S.reduction a ∧ ∃ x, ∀ t, (unit S N).hom (S.reduction.map a t) ∈ O x
    have hcov' : Sieve.generate R' ∈ S.topology (S.embedding.obj N) := by
      refine generate_mem_topology_of_openEmbeddings R' (fun _ _ h => h.1) fun y => ?_
      let U : Opens (S.reduction.obj (S.embedding.obj N)) :=
        ⟨(unit S N).hom ⁻¹' (O ((unit S N).hom y)),
          (O _).isOpen.preimage (unit S N).hom.contMDiff.continuous⟩
      refine ⟨_, openIncl _ U, ⟨openEmbedding_openIncl _ _, (unit S N).hom y, fun t => ?_⟩, ?_⟩
      · exact (range_openIncl (S.embedding.obj N) U).subset ⟨t, rfl⟩
      · rw [range_openIncl]
        exact hxO _
    refine ((hsheaf _ hcov').isSeparatedFor).ext ?_
    rintro T t ⟨W, k, a, ⟨ha, x, hx⟩, rfl⟩
    change (k ≫ a) ≫ v ≫ s = (k ≫ a) ≫ 𝟙 _
    rw [Category.assoc, Category.assoc]
    refine congrArg (k ≫ ·) ?_
    have hav : ∀ p, S.reduction.map (a ≫ v) p ∈ P x := fun p => by
      refine ⟨_, hx p, ?_⟩
      change f _ = (unit S M).hom (S.reduction.map j (S.reduction.map (a ≫ v) p))
      rw [← map_comp_apply, Category.assoc, hvj, map_comp_apply, unit_map_apply]
    have hmem : ∀ p, S.reduction.map (a ≫ v) p ∈
        Set.range (S.reduction.map (openIncl L (P x))) := fun p => by
      rw [range_openIncl]
      exact hav p
    have hw : R (openIncl L (P x)) :=
      ⟨openEmbedding_openIncl _ _, x, fun t => (range_openIncl L (P x)).subset ⟨t, rfl⟩⟩
    rw [← Category.assoc, ← openLift_comp (openEmbedding_openIncl L (P x)) _ hmem, Category.assoc,
      hs _ hw, agree _ (openIncl L (P x)) _ x hw.2.choose_spec
        (fun t => (range_openIncl L (P x)).subset ⟨t, rfl⟩),
      openLift_comp_assoc, Category.assoc, ← Category.assoc v, hvj, ← Functor.map_comp,
      Category.comp_id]
    have key := comp_embedding_map_eq (g₁ := f ≫ r x) (g₂ := 𝟙 N) (O := O x)
      (fun y hy => hrO x y hy) a hx
    rwa [S.embedding.map_id, Category.comp_id] at key
  have : IsIso v := by
    refine ⟨s, h1, ?_⟩
    rw [← cancel_epi v, ← Category.assoc, h1, Category.id_comp, Category.comp_id]
  rw [← hvj]
  exact openEmbedding_comp (isStructuredOpenEmbedding_of_iso _ _) hj

end StructuredSite

end Manifold

end
