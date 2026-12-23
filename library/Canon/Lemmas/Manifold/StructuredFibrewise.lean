import Canon.Lemmas.Manifold.StructuredSiteComparison
import Canon.Lemmas.Manifold.StructuredOverlap
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Geometry.Manifold.FiberwiseOpenEmbedding

/-!
# Fibrewise open embeddings of families of manifolds

For the site of manifolds, a square between two submersions with `d`-dimensional fibres has an
open embedding into the base change exactly when it restricts to an open embedding of each fibre
into a fibre, in the sense of `Manifold.FEmb.IsFiberwiseOpenEmbedding`. One direction tests the
base change on slices of a chart of the target, the other finds the part of a test object over the
source with the inverse function theorem.
-/

open CategoryTheory Limits Topology TopologicalSpace Filter Set Function
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite.Fibrewise

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {d : ℕ} {A N B V : SmallSmoothManifoldCat}

/-- Near each point a submersion is, in product coordinates, the second projection followed by an
open embedding of the base, the first factor having dimension `d`. -/
theorem exists_product_chart {p : N ⟶ B} (hp : IsSubmersion (S := manSite) d p) (n : N) :
    ∃ (D U : SmallSmoothManifoldCat) (F : D × U → N) (b : U ⟶ B) (t₀ : D × U),
      D.dim = d ∧ Topology.IsOpenEmbedding F ∧
        _root_.IsLocalDiffeomorph ((𝓡 D.dim).prod (𝓡 U.dim)) (𝓡 N.dim) ∞ F ∧
        Manifold.IsSmoothOpenEmbedding b ∧ (∀ t, p (F t) = b t.2) ∧ F t₀ = n := by
  obtain ⟨W, D, U, a, b, e, c, ⟨Φ⟩, -, ha, hb, hfac, rfl⟩ := Overlap.exists_chart hp n
  let Δ := prodDiffeo D U
  let i : (D ⨯ U) ≅ prodObj D U :=
    (prodIsProd D U).conePointUniqueUpToIso (prodFanIsLimit D U)
  let E : W ≅ prodObj D U := e ≪≫ i
  let k : prodObj D U ⟶ N := E.inv ≫ a
  have hE : Manifold.IsSmoothOpenEmbedding E.inv :=
    (@StructuredManifoldSite.Sanity.isOpenEmbedding_of_isIso manSite (prodObj D U) W E.inv
      (inferInstanceAs (IsIso E.inv))).2
  have hk : Manifold.IsSmoothOpenEmbedding k := isOpenEmbedding_comp ha hE
  have hkp : k ≫ p = (prodFan D U).snd ≫ b := by
    have hi : i.inv ≫ prod.snd = (prodFan D U).snd :=
      (prodIsProd D U).conePointUniqueUpToIso_inv_comp (prodFanIsLimit D U) ⟨WalkingPair.right⟩
    change (i.inv ≫ e.inv) ≫ a ≫ p = _
    rw [hfac, Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, hi]
    rfl
  refine ⟨D, U, fun t => k (Δ.symm t), b, Δ (E.hom c), ?_,
    hk.1.comp Δ.symm.toHomeomorph.isOpenEmbedding,
    fun t => IsLocalDiffeomorphAt.comp (hf := Δ.symm.isLocalDiffeomorph t) (hg := hk.2 _),
    hb, fun t => ?_, ?_⟩
  · have hd := (Φ.symm.mfderivToContinuousLinearEquiv smoothness_ne_zero
      (0 : EuclideanSpace ℝ (Fin d))).toLinearEquiv.finrank_eq
    exact ((finrank_euclideanSpace_fin (𝕜 := ℝ)).symm.trans
      (hd.symm.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))))
  · exact (DFunLike.congr_fun hkp (Δ.symm t)).trans
      (congrArg b (congrArg Prod.snd (Δ.apply_symm_apply t)))
  · change a (E.inv (Δ.symm (Δ (E.hom c)))) = a c
    rw [Δ.symm_apply_apply]
    exact congrArg a (DFunLike.congr_fun E.hom_inv_id c)

/-- The derivative of a submersion is onto and its kernel has the dimension of the fibres. -/
theorem surjective_mfderiv_and_dim_eq {p : N ⟶ B} (hp : IsSubmersion (S := manSite) d p) (n : N) :
    Surjective (mfderiv (𝓡 N.dim) (𝓡 B.dim) p n) ∧ N.dim = d + B.dim := by
  obtain ⟨D, U, F, b, t₀, hD, -, hF, hb, hpF, rfl⟩ := exists_product_chart hp n
  let eF := (hF t₀).mfderivToContinuousLinearEquiv smoothness_ne_zero
  let eb := (hb.2 t₀.2).mfderivToContinuousLinearEquiv smoothness_ne_zero
  have e : (fun t => p (F t)) = fun t => b t.2 := funext hpF
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := eb.surjective (show TangentSpace (𝓡 B.dim) (b t₀.2) from v)
    refine ⟨eF ((0 : EuclideanSpace ℝ (Fin D.dim)), w), ?_⟩
    have h1 := mfderiv_comp_apply (I := (𝓡 D.dim).prod (𝓡 U.dim)) t₀
      (mdiff p (F t₀)) ((hF t₀).mdifferentiableAt smoothness_ne_zero)
      ((0 : EuclideanSpace ℝ (Fin D.dim)), w)
    have h2 := mfderiv_comp_apply (I := (𝓡 D.dim).prod (𝓡 U.dim)) t₀ (mdiff b t₀.2)
      mdifferentiableAt_snd ((0 : EuclideanSpace ℝ (Fin D.dim)), w)
    rw [mfderiv_snd] at h2
    refine h1.symm.trans ?_
    rw [show ⇑p ∘ F = ⇑b ∘ Prod.snd from e]
    exact h2.trans hw
  · have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin D.dim) × EuclideanSpace ℝ (Fin U.dim)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin N.dim)) := eF.toLinearEquiv.finrank_eq
    have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin U.dim)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin B.dim)) := eb.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h2
    omega

/-- The kernel of the derivative of a submersion with `d`-dimensional fibres has dimension
`d`. -/
theorem finrank_ker_mfderiv {p : N ⟶ B} (hp : IsSubmersion (S := manSite) d p) (n : N) :
    Module.finrank ℝ (LinearMap.ker (mfderiv (𝓡 N.dim) (𝓡 B.dim) p n).toLinearMap) = d := by
  obtain ⟨hs, hdim⟩ := surjective_mfderiv_and_dim_eq hp n
  let L : EuclideanSpace ℝ (Fin N.dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin B.dim) :=
    (mfderiv (𝓡 N.dim) (𝓡 B.dim) p n).toLinearMap
  have h := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (show Surjective L from hs), finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ (LinearMap.ker L) = d
  omega

variable {p : A ⟶ B} {q : N ⟶ V} {f : A ⟶ N} {g : B ⟶ V}

/-- A square whose map into the base change is an open embedding restricts to an open embedding of
each fibre, given that its vertical tangent vectors lift. -/
theorem isFiberwiseOpenEmbedding_of_square (hp : IsSubmersion (S := manSite) d p)
    (hq : IsSubmersion (S := manSite) d q) (w : f ≫ q = p ≫ g)
    (hlift : ∀ (x : A) (v : TangentSpace (𝓡 N.dim) (f x)),
      mfderiv (𝓡 N.dim) (𝓡 V.dim) q (f x) v = 0 → ∃ u : TangentSpace (𝓡 A.dim) x,
        mfderiv (𝓡 A.dim) (𝓡 B.dim) p x u = 0 ∧ mfderiv (𝓡 A.dim) (𝓡 N.dim) f x u = v)
    (H : ∀ {T : SmallSmoothManifoldCat} (t : T ⟶ B) (s : T ⟶ N), s ≫ q = t ≫ g →
      ∃ (P : SmallSmoothManifoldCat) (a : P ⟶ T) (b : P ⟶ A), Manifold.IsSmoothOpenEmbedding a ∧
        a ≫ t = b ≫ p ∧ a ≫ s = b ≫ f ∧
        ∀ ⦃Z : SmallSmoothManifoldCat⦄ (z : Z ⟶ T) (w : Z ⟶ A), z ≫ t = w ≫ p → z ≫ s = w ≫ f →
          ∃ u : Z ⟶ P, u ≫ a = z ∧ u ≫ b = w) :
    Manifold.FEmb.IsFiberwiseOpenEmbedding (𝓡 A.dim) (𝓡 N.dim) (𝓡 B.dim) p q f g := by
  have hcomm : ∀ x, q (f x) = g (p x) := fun x => DFunLike.congr_fun w x
  have hinj : ∀ x x', p x = p x' → f x = f x' → x = x' := by
    intro x x' hb hf
    obtain ⟨P, a, b, ha, -, -, huniv⟩ := H (T := point) (pt (p x)) (pt (f x))
      ((pt_comp _ q).trans ((congrArg pt (hcomm x)).trans (pt_comp _ g).symm))
    obtain ⟨u, hua, hub⟩ := huniv (𝟙 point) (pt x) ((Category.id_comp _).trans (pt_comp x p).symm)
      ((Category.id_comp _).trans (pt_comp x f).symm)
    obtain ⟨u', hua', hub'⟩ := huniv (𝟙 point) (pt x')
      ((Category.id_comp _).trans ((congrArg pt hb).trans (pt_comp x' p).symm))
      ((Category.id_comp _).trans ((congrArg pt hf).trans (pt_comp x' f).symm))
    have hu : u = u' := ContMDiffMap.ext fun o =>
      ha.1.injective (DFunLike.congr_fun (hua.trans hua'.symm) o)
    subst hu
    exact congrArg (fun k : point ⟶ A => k default) (hub.symm.trans hub')
  refine ⟨hcomm, fun u => ?_, fun x v hv hfv => ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (f.contMDiff.continuous.restrict _) (fun x x' h => Subtype.ext
        (hinj x x' (x.2.trans x'.2.symm) (congrArg Subtype.val h))) (fun O hO => ?_)
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨_, hy⟩ ⟨⟨x₀, hx₀⟩, hxO, hxy⟩
    obtain rfl : f x₀ = _ := congrArg Subtype.val hxy
    obtain ⟨D, U, F, c, ⟨δ₀, u₀⟩, -, hFo, hF, hc, hqF, hF₀⟩ := exists_product_chart hq (f x₀)
    have hcu : c u₀ = g u := by
      have h := hcomm x₀
      rw [← hF₀, hqF] at h
      exact h.trans (congrArg g hx₀)
    let t : D ⟶ B := ContMDiffMap.const u
    let s : D ⟶ N := ⟨fun δ => F (δ, u₀), hF.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)⟩
    obtain ⟨P, a, b, ha, hat, has, huniv⟩ := H t s (ContMDiffMap.ext fun δ => (hqF _).trans hcu)
    obtain ⟨π₀, hπa, hπb⟩ := huniv (pt δ₀) (pt x₀)
      (ContMDiffMap.ext fun _ => hx₀.symm) (ContMDiffMap.ext fun _ => hF₀)
    let W : Set D := a '' (b ⁻¹' O')
    refine ⟨Subtype.val ⁻¹' (F '' (W ×ˢ univ)), ?_,
      (hFo.isOpenMap _ ((ha.1.isOpenMap _ (hO'.preimage b.contMDiff.continuous)).prod
        isOpen_univ)).preimage continuous_subtype_val, ⟨(δ₀, u₀), ⟨⟨π₀ default, ?_, ?_⟩, trivial⟩,
        hF₀⟩⟩
    · rintro ⟨_, hy'⟩ ⟨⟨δ, u'⟩, ⟨⟨π, hπ, rfl⟩, -⟩, rfl⟩
      have hu' : u' = u₀ := hc.1.injective (((hqF _).symm.trans hy').trans hcu.symm)
      subst hu'
      refine ⟨⟨b π, ((DFunLike.congr_fun hat π).symm :)⟩, hπ, Subtype.ext ?_⟩
      exact (DFunLike.congr_fun has π).symm
    · change b (π₀ default) ∈ O'
      rw [show b (π₀ default) = x₀ from DFunLike.congr_fun hπb default]
      exact hxO
    · exact DFunLike.congr_fun hπa default
  · let L : LinearMap.ker (mfderiv (𝓡 A.dim) (𝓡 B.dim) p x).toLinearMap →ₗ[ℝ]
        LinearMap.ker (mfderiv (𝓡 N.dim) (𝓡 V.dim) q (f x)).toLinearMap :=
      ((mfderiv (𝓡 A.dim) (𝓡 N.dim) f x).toLinearMap.comp (Submodule.subtype _)).codRestrict _
        fun v => by
          refine LinearMap.mem_ker.2 ?_
          have h1 := (mfderiv_hom_comp_apply f q x rfl v.1).symm
          rw [w, mfderiv_hom_comp_apply p g x rfl] at h1
          exact h1.trans ((congrArg _ (LinearMap.mem_ker.1 v.2)).trans (map_zero _))
    have hL : Surjective L := fun v => by
      obtain ⟨u, hu, huv⟩ := hlift x v.1 (LinearMap.mem_ker.1 v.2)
      exact ⟨⟨u, LinearMap.mem_ker.2 hu⟩, Subtype.ext huv⟩
    have : FiniteDimensional ℝ (TangentSpace (𝓡 A.dim) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin A.dim)))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 N.dim) (f x)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin N.dim)))
    have hdim : Module.finrank ℝ (LinearMap.ker (mfderiv (𝓡 A.dim) (𝓡 B.dim) p x).toLinearMap) =
        Module.finrank ℝ (LinearMap.ker (mfderiv (𝓡 N.dim) (𝓡 V.dim) q (f x)).toLinearMap) :=
      (finrank_ker_mfderiv hp x).trans (finrank_ker_mfderiv hq (f x)).symm
    have hLi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hL
    exact congrArg Subtype.val (hLi (a₁ := ⟨v, LinearMap.mem_ker.2 hv⟩) (a₂ := 0)
      (Subtype.ext (hfv.trans (map_zero L ▸ rfl))))

/-- A square that restricts to an open embedding of each fibre has a smooth inverse near each
point of a test object over which the source has a point. -/
theorem exists_local_lift (hp : IsSubmersion (S := manSite) d p)
    (hq : IsSubmersion (S := manSite) d q) (w : f ≫ q = p ≫ g)
    (himm : ∀ (x : A) (v : TangentSpace (𝓡 A.dim) x), mfderiv (𝓡 A.dim) (𝓡 B.dim) p x v = 0 →
      mfderiv (𝓡 A.dim) (𝓡 N.dim) f x v = 0 → v = 0)
    {T : SmallSmoothManifoldCat} (t : T ⟶ B) (s : T ⟶ N) (hts : s ≫ q = t ≫ g) {τ₀ : T} {x₀ : A}
    (hx : p x₀ = t τ₀) (hy : f x₀ = s τ₀) :
    ∃ β : T → A, ContMDiffAt (𝓡 T.dim) (𝓡 A.dim) ∞ β τ₀ ∧
      ∀ᶠ τ in 𝓝 τ₀, p (β τ) = t τ ∧ f (β τ) = s τ := by
  obtain ⟨D, U, F, c, z₀, hD, -, hF, hc, hqF, hF₀⟩ := exists_product_chart hq (f x₀)
  let G := (hF z₀).localInverse
  have hG₀ : f x₀ ∈ G.source := hF₀ ▸ (hF z₀).localInverse_mem_source
  have hfG : ∀ y ∈ G.source, F (G y) = y := fun y h => (hF z₀).localInverse_right_inv h
  have hGc : ∀ y ∈ G.source, ContMDiffAt (𝓡 N.dim) ((𝓡 D.dim).prod (𝓡 U.dim)) ∞ G y := fun y h =>
    G.contMDiffOn.contMDiffAt (G.open_source.mem_nhds h)
  let Φ : A → D × B := fun x => ((G (f x)).1, p x)
  have hnear : ∀ᶠ x in 𝓝 x₀, f x ∈ G.source :=
    f.contMDiff.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hG₀)
  have hΦ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 B.dim)) ∞ Φ x :=
    hnear.mono fun x hx' =>
      ((hGc _ hx').comp x f.contMDiff.contMDiffAt).fst.prodMk p.contMDiff.contMDiffAt
  have hγ : MDifferentiableAt (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 U.dim)) (fun x => G (f x)) x₀ :=
    ((hGc _ hG₀).comp x₀ f.contMDiff.contMDiffAt).mdifferentiableAt smoothness_ne_zero
  have hinj : Injective (mfderiv (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 B.dim)) Φ x₀) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hd : HasMFDerivAt (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 B.dim)) Φ x₀ _ :=
      ((hasMFDerivAt_fst (G (f x₀))).comp x₀ hγ.hasMFDerivAt).prodMk (mdiff p x₀).hasMFDerivAt
    rw [hd.mfderiv] at hv
    have hv1 : (mfderiv (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 U.dim)) (fun x => G (f x)) x₀ v).1 = 0 :=
      congrArg Prod.fst hv
    have hv2 : mfderiv (𝓡 A.dim) (𝓡 B.dim) p x₀ v = 0 := congrArg Prod.snd hv
    have hev : (fun x => c (G (f x)).2) =ᶠ[𝓝 x₀] fun x => g (p x) := hnear.mono fun x hx' => by
      change c (G (f x)).2 = g (p x)
      rw [← hqF, hfG _ hx']
      exact DFunLike.congr_fun w x
    let eb := (hc.2 (G (f x₀)).2).mfderivToContinuousLinearEquiv smoothness_ne_zero
    have h2 : eb ((mfderiv (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 U.dim)) (fun x => G (f x)) x₀ v).2) = 0 := by
      have e1 := ((mdiff c (G (f x₀)).2).hasMFDerivAt.comp x₀
        ((hasMFDerivAt_snd (G (f x₀))).comp x₀ hγ.hasMFDerivAt)).mfderiv
      have e2 := ((mdiff g (p x₀)).hasMFDerivAt.comp x₀ (mdiff p x₀).hasMFDerivAt).mfderiv
      have e3 := hev.mfderiv_eq (I := 𝓡 A.dim) (I' := 𝓡 V.dim)
      have e4 := congrArg (fun L => L v) (e1.symm.trans (e3.trans e2))
      refine Eq.trans e4 ?_
      refine ((congrArg (mfderiv (𝓡 B.dim) (𝓡 V.dim) g (p x₀)) hv2).trans (map_zero _) :)
    have h20 := eb.injective (h2.trans (map_zero eb).symm)
    refine himm x₀ v hv2 ?_
    have hev' : (fun x => F (G (f x))) =ᶠ[𝓝 x₀] f := hnear.mono fun x hx' => hfG _ hx'
    rw [← hev'.mfderiv_eq]
    refine (mfderiv_comp_apply x₀ ((hF _).mdifferentiableAt smoothness_ne_zero) hγ v).trans ?_
    exact (congrArg _ (Prod.ext hv1 h20)).trans (map_zero _)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin A.dim)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin D.dim) × EuclideanSpace ℝ (Fin B.dim)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, hD, (surjective_mfderiv_and_dim_eq hp x₀).2]
  have hloc : IsLocalDiffeomorphAt (𝓡 A.dim) ((𝓡 D.dim).prod (𝓡 B.dim)) ∞ Φ x₀ :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv smoothness_ne_zero
      BoundarylessManifold.isInteriorPoint hΦ
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  let σ : T → D × B := fun τ => ((G (s τ)).1, t τ)
  have hσ₀ : σ τ₀ = Φ x₀ := Prod.ext (congrArg (fun y => (G y).1) hy.symm) hx.symm
  have hs₀ : s τ₀ ∈ G.source := hy ▸ hG₀
  have hσ : ContMDiffAt (𝓡 T.dim) ((𝓡 D.dim).prod (𝓡 B.dim)) ∞ σ τ₀ :=
    ((hGc _ hs₀).comp τ₀ s.contMDiff.contMDiffAt).fst.prodMk t.contMDiff.contMDiffAt
  refine ⟨hloc.localInverse ∘ σ,
    hloc.localInverse_contMDiffAt.comp_of_eq hσ hσ₀, ?_⟩
  have hβ₀ : hloc.localInverse (σ τ₀) = x₀ := by
    rw [hσ₀]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have h1 : ∀ᶠ τ in 𝓝 τ₀, σ τ ∈ hloc.localInverse.source := hσ.continuousAt.preimage_mem_nhds
    (hloc.localInverse_open_source.mem_nhds (hσ₀ ▸ hloc.localInverse_mem_source))
  have h2 : ∀ᶠ τ in 𝓝 τ₀, f (hloc.localInverse (σ τ)) ∈ G.source := by
    refine ((f.contMDiff.contMDiffAt.comp τ₀
      (hloc.localInverse_contMDiffAt.comp_of_eq hσ hσ₀)).continuousAt.preimage_mem_nhds
      (G.open_source.mem_nhds ?_))
    change f (hloc.localInverse (σ τ₀)) ∈ G.source
    rw [hβ₀]; exact hG₀
  have h3 : ∀ᶠ τ in 𝓝 τ₀, s τ ∈ G.source :=
    s.contMDiff.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hs₀)
  filter_upwards [h1, h2, h3] with τ hτ hfτ hsτ
  change p (hloc.localInverse (σ τ)) = t τ ∧ f (hloc.localInverse (σ τ)) = s τ
  generalize hξ : hloc.localInverse (σ τ) = ξ at hfτ
  have hΦξ : Φ ξ = σ τ := hξ ▸ hloc.localInverse_right_inv hτ
  have hpξ : p ξ = t τ := congrArg Prod.snd hΦξ
  refine ⟨hpξ, ?_⟩
  have hsnd : c (G (f ξ)).2 = c (G (s τ)).2 := by
    rw [← hqF, ← hqF, hfG _ hfτ, hfG _ hsτ]
    exact (DFunLike.congr_fun w ξ).trans
      ((congrArg g hpξ).trans (DFunLike.congr_fun hts τ).symm)
  rw [← hfG _ hfτ, ← hfG _ hsτ]
  exact congrArg F (Prod.ext (congrArg Prod.fst hΦξ :) (hc.1.injective hsnd))

/-- A square that restricts to an open embedding of each fibre has an open embedding into the
base change. -/
theorem square_of_isFiberwiseOpenEmbedding (hp : IsSubmersion (S := manSite) d p)
    (hq : IsSubmersion (S := manSite) d q) (w : f ≫ q = p ≫ g)
    (h : Manifold.FEmb.IsFiberwiseOpenEmbedding (𝓡 A.dim) (𝓡 N.dim) (𝓡 B.dim) p q f g)
    {T : SmallSmoothManifoldCat} (t : T ⟶ B) (s : T ⟶ N) (hts : s ≫ q = t ≫ g) :
    ∃ (P : SmallSmoothManifoldCat) (a : P ⟶ T) (b : P ⟶ A), Manifold.IsSmoothOpenEmbedding a ∧
      a ≫ t = b ≫ p ∧ a ≫ s = b ≫ f ∧
      ∀ ⦃Z : SmallSmoothManifoldCat⦄ (z : Z ⟶ T) (w : Z ⟶ A), z ≫ t = w ≫ p → z ≫ s = w ≫ f →
        ∃ u : Z ⟶ P, u ≫ a = z ∧ u ≫ b = w := by
  obtain ⟨_, hemb, himm⟩ := h
  have uniq : ∀ x x', p x = p x' → f x = f x' → x = x' := fun x x' hb hf =>
    congrArg Subtype.val ((hemb (p x')).injective (a₁ := ⟨x, hb⟩) (a₂ := ⟨x', rfl⟩)
      (Subtype.ext hf))
  let O : Opens T := ⟨{τ | ∃ x, p x = t τ ∧ f x = s τ}, isOpen_iff_mem_nhds.2 fun τ ⟨x, hx, hy⟩ =>
    let ⟨β, _, hβ⟩ := exists_local_lift hp hq w himm t s hts hx hy
    hβ.mono fun τ' h => ⟨β τ', h⟩⟩
  let a := subIncl T O
  have haO : ∀ π, a π ∈ O := fun π => (subDiffeo T O π).2
  let b₀ : subObj T O → A := fun π => (haO π).choose
  have hb₀ : ∀ π, p (b₀ π) = t (a π) ∧ f (b₀ π) = s (a π) := fun π => (haO π).choose_spec
  have hb : ContMDiff (𝓡 (subObj T O).dim) (𝓡 A.dim) ∞ b₀ := fun π => by
    obtain ⟨β, hβ, hev⟩ := exists_local_lift hp hq w himm t s hts (hb₀ π).1 (hb₀ π).2
    refine (hβ.comp π a.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [a.contMDiff.continuous.continuousAt.eventually hev] with π' h'
    exact uniq _ _ ((hb₀ π').1.trans h'.1.symm) ((hb₀ π').2.trans h'.2.symm)
  let b : subObj T O ⟶ A :=
    (⟨b₀, hb⟩ : C^∞⟮𝓡 (subObj T O).dim, subObj T O; 𝓡 A.dim, A⟯)
  refine ⟨_, a, b, subIncl_isOpenEmbedding T O, ContMDiffMap.ext fun π => (hb₀ π).1.symm,
    ContMDiffMap.ext fun π => (hb₀ π).2.symm, fun Z z k hzt hzs => ?_⟩
  have hk : ∀ ζ, p (k ζ) = t (z ζ) ∧ f (k ζ) = s (z ζ) := fun ζ =>
    ⟨(DFunLike.congr_fun hzt ζ).symm, (DFunLike.congr_fun hzs ζ).symm⟩
  obtain ⟨u, hu⟩ := exists_factor (subIncl_isOpenEmbedding T O) z fun ζ =>
    mem_range_subIncl T O ⟨k ζ, hk ζ⟩
  refine ⟨u, hu, ContMDiffMap.ext fun ζ => ?_⟩
  have e : a (u ζ) = z ζ := DFunLike.congr_fun hu ζ
  exact uniq _ _ ((hb₀ (u ζ)).1.trans ((congrArg t e).trans (hk ζ).1.symm))
    ((hb₀ (u ζ)).2.trans ((congrArg s e).trans (hk ζ).2.symm))

end StructuredManifoldSite.Fibrewise

namespace StructuredManifoldSite

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

/-- For the manifolds the bundle maps with an open embedding into the base change are exactly
those that restrict to an open embedding of each fibre into a fibre. -/
theorem pullbackOpenEmbedding_manSite_iff {d : ℕ} {X Y : (manSite.fembObj d).FullSubcategory}
    (φ : X ⟶ Y) :
    manSite.pullbackOpenEmbedding d φ ↔
      Manifold.FEmb.IsFiberwiseOpenEmbedding (𝓡 (manSite.reduction.obj X.obj.left).dim)
        (𝓡 (manSite.reduction.obj Y.obj.left).dim) (𝓡 (manSite.reduction.obj X.obj.right).dim)
        (manSite.reduction.map X.obj.hom) (manSite.reduction.map Y.obj.hom)
        (manSite.reduction.map φ.hom.left) (manSite.reduction.map φ.hom.right) := by
  let A : SmallSmoothManifoldCat := X.obj.left
  let B : SmallSmoothManifoldCat := X.obj.right
  let N : SmallSmoothManifoldCat := Y.obj.left
  let V : SmallSmoothManifoldCat := Y.obj.right
  let p : A ⟶ B := X.obj.hom
  let q : N ⟶ V := Y.obj.hom
  let f : A ⟶ N := φ.hom.left
  let g : B ⟶ V := φ.hom.right
  have w : f ≫ q = p ≫ g := Arrow.w φ.hom
  constructor
  · intro h
    refine Fibrewise.isFiberwiseOpenEmbedding_of_square (p := p) (q := q) (f := f) (g := g)
      X.property.1 Y.property.1 w (fun x v hv => exists_vertical_lift φ h x v hv) ?_
    intro T t s hts
    obtain ⟨P, a, b, ha, hat, has, huniv⟩ := h t s hts
    exact ⟨P, a, b, (manSite_isOpenEmbedding_iff a).1 ha, hat, has,
      fun _ z k h1 h2 => huniv z k h1 h2⟩
  · intro h T t s hts
    obtain ⟨P, a, b, ha, hat, has, huniv⟩ := Fibrewise.square_of_isFiberwiseOpenEmbedding (p := p)
      (q := q) (f := f) (g := g) X.property.1 Y.property.1 w h t s hts
    exact ⟨P, a, b, (manSite_isOpenEmbedding_iff a).2 ha, hat, has,
      fun Z z k h1 h2 => huniv (Z := Z) z k h1 h2⟩

end StructuredManifoldSite
