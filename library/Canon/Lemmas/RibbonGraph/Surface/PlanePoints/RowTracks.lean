/-
Morphisms of the skein category of the plane traced by points moving in one row.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Fork

/-!
# Row tracks

Points that move on the line of first coordinate `1 / 2` in a fixed order, framed across the line
to the right, trace a row track. Row tracks with the same source and target are equal: straight
homotopies keep the order and the side of the framings. Composites of row tracks are row tracks,
and so are the identifications of rows at two planes with the row of both, the reassociations of
rows and, placed in the two planes, pairs of row tracks.

## Main definitions

* `RibbonGraphB.SkeinCat.IsRowTrack`: the property of a morphism.

## Main statements

* `RibbonGraphB.SkeinCat.frameTrack_eq_of_segment`: motions joined by straight homotopies.
* `RibbonGraphB.SkeinCat.IsRowTrack.unique`, `IsRowTrack.comp`: uniqueness and composition.
* `RibbonGraphB.SkeinCat.isRowTrack_drawn_struct`, `isRowTrack_pairRows`,
  `IsRowTrack.pairJuxtapose_map`: the examples.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {n : ℕ}

/-- One motion after another, at double speed. -/
def framePathTrans (x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) (t : ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  if t ≤ 1 / 2 then x i (2 * t) else y i (2 * t - 1)

theorem framePathTrans_of_le (x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) {t : ℝ}
    (h : t ≤ 1 / 2) : framePathTrans x y i t = x i (2 * t) :=
  if_pos h

theorem framePathTrans_of_lt (x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) {t : ℝ}
    (h : 1 / 2 < t) : framePathTrans x y i t = y i (2 * t - 1) :=
  if_neg h.not_ge

theorem framePathTrans_zero (x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    framePathTrans x y i 0 = x i 0 := by
  rw [framePathTrans_of_le _ _ _ (by norm_num), mul_zero]

theorem framePathTrans_one (x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (i : Fin n) :
    framePathTrans x y i 1 = y i 1 := by
  rw [framePathTrans_of_lt _ _ _ (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]

/-- What a family satisfies at every time of two motions it satisfies at every time of both. -/
theorem framePathTrans_forall {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    {p : (Fin n → (ℝ × ℝ) × (ℝ × ℝ)) → Prop} (hx : ∀ t ∈ Icc (0 : ℝ) 1, p (x · t))
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, p (y · t)) :
    ∀ t ∈ Icc (0 : ℝ) 1, p (framePathTrans x y · t) := fun t ht => by
  rcases le_or_gt t (1 / 2) with h | h
  · simp only [framePathTrans_of_le _ _ _ h]
    exact hx _ ⟨by linarith [ht.1], by linarith⟩
  · simp only [framePathTrans_of_lt _ _ _ h]
    exact hy _ ⟨by linarith, by linarith [ht.2]⟩

/-- At the middle both motions stand at the joint. -/
theorem IsFramePath.eventually_trans_middle {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : IsFramePath x) (hy : IsFramePath y) (h : ∀ i, x i 1 = y i 0) (i : Fin n) :
    ∀ᶠ t in 𝓝 (1 / 2 : ℝ), x i (2 * t) = x i 1 ∧ y i (2 * t - 1) = x i 1 := by
  refine (((by fun_prop : Continuous fun t : ℝ => 2 * t).tendsto' (1 / 2 : ℝ) 1 (by norm_num) :
    Tendsto (fun t : ℝ => 2 * t) (𝓝 (1 / 2)) (𝓝 1)).eventually (hx.top i)).and ?_
  refine (((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).tendsto' (1 / 2 : ℝ) 0
    (by norm_num) : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 (1 / 2)) (𝓝 0)).eventually
      (hy.bottom i)).mono fun t ht => ?_
  rw [ht, h]

/-- Motions that meet form a motion. -/
theorem IsFramePath.trans {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
    (hy : IsFramePath y) (h : ∀ i, x i 1 = y i 0) : IsFramePath (framePathTrans x y) where
  contDiff i := by
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · exact ((hx.contDiff i).comp (contDiff_const.mul contDiff_id)).contDiffAt.congr_of_eventuallyEq
        ((eventually_lt_nhds ht).mono fun s hs => framePathTrans_of_le _ _ _ hs.le)
    · refine (contDiffAt_const (c := x i 1)).congr_of_eventuallyEq
        ((hx.eventually_trans_middle hy h i).mono fun s hs => ?_)
      unfold framePathTrans
      split_ifs
      exacts [hs.1, hs.2]
    · exact ((hy.contDiff i).comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).contDiffAt.congr_of_eventuallyEq
        ((eventually_gt_nhds ht).mono fun s hs => framePathTrans_of_lt _ _ _ hs)
  snd_ne_zero := framePathTrans_forall (p := fun u => ∀ i, (u i).2 ≠ 0) hx.snd_ne_zero
    hy.snd_ne_zero
  injective := framePathTrans_forall (p := fun u => Injective fun i => (u i).1) hx.injective
    hy.injective
  bottom i := by
    rw [framePathTrans_zero]
    filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num),
      ((by fun_prop : Continuous fun t : ℝ => 2 * t).tendsto' (0 : ℝ) 0 (mul_zero (2 : ℝ)) :
        Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0)).eventually (hx.bottom i)] with t ht hb
    rw [framePathTrans_of_le _ _ _ ht.le, hb]
  top i := by
    rw [framePathTrans_one]
    filter_upwards [eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num),
      ((by fun_prop : Continuous fun t : ℝ => 2 * t - 1).tendsto' (1 : ℝ) 1
        (by norm_num) : Tendsto (fun t : ℝ => 2 * t - 1) (𝓝 1) (𝓝 1)).eventually
          (hy.top i)] with t ht hb
    rw [framePathTrans_of_lt _ _ _ ht, hb]

/-- Points moving in one row: on the line of first coordinate `1 / 2`, in a fixed order, framed
across the line to the right. -/
structure IsRowPath (x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) : Prop where
  isFramePath : IsFramePath x
  fst_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (x i t).1.1 = 1 / 2
  right : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (x i t).2.2 = 0 ∧ 0 < (x i t).2.1
  strictMono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun i => (x i t).1.2

/-- Points in a row are a motion as soon as they move smoothly and stand still near the ends. -/
theorem IsRowPath.mk' {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hc : ∀ i, ContDiff ℝ ∞ (x i))
    (hb : ∀ i, ∀ᶠ t in 𝓝 0, x i t = x i 0) (ht : ∀ i, ∀ᶠ t in 𝓝 1, x i t = x i 1)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (x i t).1.1 = 1 / 2)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, (x i t).2.2 = 0 ∧ 0 < (x i t).2.1)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun i => (x i t).1.2) : IsRowPath x where
  isFramePath :=
    { contDiff := hc
      snd_ne_zero := fun t h i e => (hr t h i).2.ne' (congrArg Prod.fst e)
      injective := fun t h _ _ e => (hm t h).injective (congrArg Prod.snd e :)
      bottom := hb
      top := ht }
  fst_eq := hf
  right := hr
  strictMono := hm

variable {C : Type u}

/-- The order in a row determines the enumeration of its points. -/
theorem framedPoints_inj {m : ℕ} {x : Fin n → (ℝ × ℝ) × (ℝ × ℝ)} {y : Fin m → (ℝ × ℝ) × (ℝ × ℝ)}
    {a : Fin n → C} {b : Fin m → C} (hx : StrictMono fun i => (x i).1.2)
    (hy : StrictMono fun i => (y i).1.2) (h : framedPoints x a = framedPoints y b) :
    ∃ e : n = m, ∀ i, x i = y (Fin.cast e i) ∧ a i = b (Fin.cast e i) := by
  have hr : range (fun i => (x i).1.2) = range fun i => (y i).1.2 := by
    have e := congrArg
      (image fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => z.1.proj.2) h
    simp only [framedPoints, ← range_comp] at e
    exact e
  have hnm : n = m := by
    have e := congrArg Set.ncard hr
    rwa [ncard_range_of_injective hx.injective, ncard_range_of_injective hy.injective,
      Nat.card_fin, Nat.card_fin] at e
  subst hnm
  refine ⟨rfl, fun i => ?_⟩
  have hs := (hx.range_inj hy).1 hr
  obtain ⟨j, hj⟩ : ((⟨(x i).1, (x i).2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a i, true) ∈
      framedPoints y b := h ▸ mem_range_self i
  obtain rfl : j = i := hy.injective ((congrArg (fun z :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => z.1.proj.2) hj).trans (congrFun hs i))
  exact ⟨Prod.ext (congrArg (·.1.proj) hj).symm
    (congrArg (fun z : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool => (z.1.snd : ℝ × ℝ)) hj).symm,
    (congrArg (·.2.1) hj).symm⟩

variable [Category.{v} C]

/-- A strand moved level by level is the strand of the moved path. -/
theorem frameStrand_across_levelMap {f : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => f z.1 z.2) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u) (a : C) :
    (frameStrand u a).across (levelMap f c id) =
      frameStrand (fun t => (f (c t) (u t).1, fderiv ℝ (f (c t)) (u t).1 (u t).2)) a := by
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => f z.1 z.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  have hd : ContDiff ℝ ∞ fun t => fderiv ℝ (f (c t)) (u t).1 :=
    (hf.comp (f := fun z : ℝ × (ℝ × ℝ) => (c z.1, z.2)) ((hc.comp contDiff_fst).prodMk
      contDiff_snd)).fderiv hu.fst (by simp)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : ℝ × (ℝ × ℝ) => f (c z.1) (planeFrame (u z.1) z.2)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hf.comp (f := fun z : ℝ × (ℝ × ℝ) => (c z.1, planeFrame (u z.1) z.2))
      ((hc.comp contDiff_fst).prodMk (contDiff_uncurry_planeFrame.comp
        ((hu.comp contDiff_fst).prodMk contDiff_snd)))).contMDiff
  have hlm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (levelMap (fun t => planeFrame (u t)) id id) :=
    contMDiff_levelMap (contDiff_uncurry_planeFrame.contMDiff.comp
      ((hu.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)) contDiff_id contDiff_id
  rw [frameStrand, SurfaceFigure.across_comp _
    (fun z _ => (contMDiff_levelMap hfs hc contDiff_id).mdifferentiableAt (by simp))
    fun z _ => hlm.mdifferentiableAt (by simp)]
  refine cylinder_single_across_eq_frameStrand (f := fun t p => f (c t) (planeFrame (u t) p)) hg
    contDiff_id (u := fun t => (f (c t) (u t).1, fderiv ℝ (f (c t)) (u t).1 (u t).2))
    ((hf.comp (f := fun t => (c t, (u t).1)) (hc.prodMk hu.fst)).prodMk (hd.clm_apply hu.snd))
    _ _ a (fun s => congrArg (f (c s)) (planeFrame_centre (u s))) fun s => ?_
  have h1 : DifferentiableAt ℝ (f (c s)) (planeFrame (u s) (1 / 2, 1 / 2)) :=
    (hf.comp (f := fun p : ℝ × ℝ => (c s, p)) (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) _
  refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) (mfderiv_eq_fderiv.trans
    (h1.hasFDerivAt.comp _ (hasFDerivAt_planeFrame (u s) (1 / 2, 1 / 2))).fderiv)).trans ?_
  rw [ContinuousLinearMap.comp_apply, planeFrame_centre]
  congr 1
  simp

namespace SkeinCat

variable [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  (k : Type w) [CommRing k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- **Straight homotopies.** Motions with the same ends that straight segments join through
motions have the same track. -/
theorem frameTrack_eq_of_segment {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    {a : Fin n → C} {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
    (hy : IsFramePath y) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) (hA' : A.pts = framedPoints (y · 0) a)
    (hB' : B.pts = framedPoints (y · 1) a) (h0 : ∀ i, x i 0 = y i 0) (h1 : ∀ i, x i 1 = y i 1)
    (hne : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
      ((1 - σ) • x i t + σ • y i t).2 ≠ 0)
    (hinj : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      Injective fun i => ((1 - σ) • x i t + σ • y i t).1) :
    frameTrack k θ hx hA hB = frameTrack k θ hy hA' hB' := by
  let W : ℝ → Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun σ i t => (1 - σ) • x i t + σ • y i t
  have hW0 : W 0 = x := by
    funext i t
    simp [W]
  have hW1 : W 1 = y := by
    funext i t
    simp [W]
  have hmix : ∀ (σ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)), (1 - σ) • z + σ • z = z := fun σ z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hlow : ∀ i, ∀ᶠ t in 𝓝 0, ∀ σ, W σ i t = x i t := fun i =>
    ((hx.bottom i).and (hy.bottom i)).mono fun t ht σ => by
      simp only [W]
      rw [ht.1, ht.2, ← h0, hmix]
  have hhigh : ∀ i, ∀ᶠ t in 𝓝 1, ∀ σ, W σ i t = x i t := fun i =>
    ((hx.top i).and (hy.top i)).mono fun t ht σ => by
      simp only [W]
      rw [ht.1, ht.2, ← h1, hmix]
  have hWp : ∀ σ ∈ Icc (0 : ℝ) 1, IsFramePath (W σ) := fun σ hσ =>
    { contDiff := fun i => ((hx.contDiff i).const_smul (1 - σ)).add ((hy.contDiff i).const_smul σ)
      snd_ne_zero := fun t ht i => hne σ hσ t ht i
      injective := fun t ht => hinj σ hσ t ht
      bottom := fun i => ((hlow i).and (hx.bottom i)).mono fun t ht => by
        rw [ht.1 σ, ht.2, (hlow i).self_of_nhds σ]
      top := fun i => ((hhigh i).and (hx.top i)).mono fun t ht => by
        rw [ht.1 σ, ht.2, (hhigh i).self_of_nhds σ] }
  have key := frameTrack_eq_of_homotopy k θ W (fun i => by
      have := hx.contDiff i
      have := hy.contDiff i
      fun_prop)
    hWp (fun i => (hlow i).mono fun t ht σ _ => (ht σ).trans (congrFun (congrFun hW0 i) t).symm)
    (fun i => (hhigh i).mono fun t ht σ _ => (ht σ).trans (congrFun (congrFun hW0 i) t).symm)
    (A := A) (B := B) (a := a) (hW0 ▸ hA) (hW0 ▸ hB) (hW1 ▸ hA') (hW1 ▸ hB')
  exact ((frameTrack_congr k θ hx hA hB _ _ _ fun i t _ =>
      Eventually.of_forall fun s => (congrFun (congrFun hW0 i) s).symm).trans key).trans
    (frameTrack_congr k θ _ _ _ hy hA' hB' fun i t _ =>
      Eventually.of_forall fun s => congrFun (congrFun hW1 i) s)

/-- A morphism that points moving in a row trace. -/
def IsRowTrack {P Q : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin n → C) (hx : IsRowPath x)
    (hA : (boundary k θ P).pts = framedPoints (x · 0) a)
    (hB : (boundary k θ Q).pts = framedPoints (x · 1) a),
    f = frameTrack k θ hx.isFramePath hA hB

variable {k θ} {P Q R : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}

/-- Identifications of objects do not matter. -/
theorem IsRowTrack.of_arrow {f : P ⟶ Q} {P' Q' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    {g : P' ⟶ Q'} (h : Arrow.mk f = Arrow.mk g) (hg : IsRowTrack k θ g) : IsRowTrack k θ f := by
  obtain rfl : P = P' := congrArg (·.left) h
  obtain rfl : Q = Q' := congrArg (·.right) h
  rwa [Arrow.mk_injective _ _ h]

theorem IsRowTrack.eqToHom_comp {f : P ⟶ Q} (hf : IsRowTrack k θ f) (h : R = P) :
    IsRowTrack k θ (eqToHom h ≫ f) := by
  subst h
  rwa [eqToHom_refl, Category.id_comp]

/-- **Row tracks with the same ends are equal.** -/
theorem IsRowTrack.unique {f g : P ⟶ Q} (hf : IsRowTrack k θ f) (hg : IsRowTrack k θ g) :
    f = g := by
  obtain ⟨n, x, a, hx, hA, hB, rfl⟩ := hf
  obtain ⟨m, y, b, hy, hA', hB', rfl⟩ := hg
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨rfl, e0⟩ := framedPoints_inj (hx.strictMono 0 h0) (hy.strictMono 0 h0)
    (hA.symm.trans hA')
  obtain ⟨_, e1⟩ := framedPoints_inj (hx.strictMono 1 h1) (hy.strictMono 1 h1) (hB.symm.trans hB')
  obtain rfl : a = b := funext fun i => (e0 i).2
  refine frameTrack_eq_of_segment k θ _ _ hA hB hA' hB' (fun i => (e0 i).1) (fun i => (e1 i).1)
    (fun σ hσ t ht i h => ?_) fun σ hσ t ht => StrictMono.injective fun i j hij => ?_
  · have hc := convex_Ioi (0 : ℝ) (hx.right t ht i).2 (hy.right t ht i).2 (sub_nonneg.2 hσ.2)
      hσ.1 (sub_add_cancel _ _)
    exact (ne_of_gt hc) (congrArg (fun z : ℝ × ℝ => z.1) h)
  · refine Prod.mk_lt_mk.2 (Or.inr ⟨?_, ?_⟩)
    · simp [hx.fst_eq t ht, hy.fst_eq t ht]
    · have hi := hx.strictMono t ht hij
      have hj := hy.strictMono t ht hij
      rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
      · simpa using hi
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hi.le (sub_nonneg.2 hσ.2))
          ((mul_lt_mul_iff_right₀ hσ0).2 hj)

/-- Tracks of motions that meet compose to the track of one after the other. -/
theorem frameTrack_trans {n : ℕ} {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    {a : Fin n → C} {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
    (hy : IsFramePath y) (hxy : ∀ i, x i 1 = y i 0) (hA : A.pts = framedPoints (x · 0) a)
    (hB : B.pts = framedPoints (x · 1) a) (hB' : B.pts = framedPoints (y · 0) a)
    (hD : D.pts = framedPoints (y · 1) a) (hA' : A.pts = framedPoints (framePathTrans x y · 0) a)
    (hD' : D.pts = framedPoints (framePathTrans x y · 1) a) :
    frameTrack k θ hx hA hB ≫ frameTrack k θ hy hB' hD =
      frameTrack k θ (hx.trans hy hxy) hA' hD' := by
  refine frameTrack_comp k θ hx hy (hx.trans hy hxy) hA hB hB' hD _ _ (fun i t ht => ?_)
    fun i t ht => ?_
  · filter_upwards [((by fun_prop : Continuous fun s : ℝ => s / 2).tendsto' t (t / 2) rfl :
      Tendsto (fun s : ℝ => s / 2) (𝓝 t) (𝓝 (t / 2))).eventually
        (eventually_or_of_lt hx hy hxy i ht.2)] with s hs
    rcases hs with hs | hs
    · rw [framePathTrans_of_le _ _ _ hs, show 2 * (s / 2) = s by ring]
    · unfold framePathTrans
      have h2 : x i (2 * (s / 2)) = x i s := by rw [show 2 * (s / 2) = s by ring]
      split_ifs
      exacts [h2.symm, by rw [← h2, hs.1, hs.2]]
  · filter_upwards [((by fun_prop : Continuous fun s : ℝ => (1 + s) / 2).tendsto' t ((1 + t) / 2)
      rfl : Tendsto (fun s : ℝ => (1 + s) / 2) (𝓝 t) (𝓝 ((1 + t) / 2))).eventually
        (eventually_or_of_gt hx hy hxy i ht.1)] with s hs
    rcases hs with hs | hs
    · rw [framePathTrans_of_lt _ _ _ hs, show 2 * ((1 + s) / 2) - 1 = s by ring]
    · unfold framePathTrans
      have h2 : y i (2 * ((1 + s) / 2) - 1) = y i s := by
        rw [show 2 * ((1 + s) / 2) - 1 = s by ring]
      split_ifs
      exacts [by rw [← h2, hs.2, hs.1], h2.symm]
where
  eventually_or_of_lt {n : ℕ} {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
      (hy : IsFramePath y) (h : ∀ i, x i 1 = y i 0) (i : Fin n) {t : ℝ} (ht : t ≤ 1) :
      ∀ᶠ s in 𝓝 (t / 2), s ≤ 1 / 2 ∨ (x i (2 * s) = x i 1 ∧ y i (2 * s - 1) = x i 1) := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact (hx.eventually_trans_middle hy h i).mono fun _ hs => Or.inr hs
    · exact (eventually_lt_nhds (show t / 2 < 1 / 2 by linarith)).mono fun _ hs => Or.inl hs.le
  eventually_or_of_gt {n : ℕ} {x y : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hx : IsFramePath x)
      (hy : IsFramePath y) (h : ∀ i, x i 1 = y i 0) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
      ∀ᶠ s in 𝓝 ((1 + t) / 2), 1 / 2 < s ∨ (x i (2 * s) = x i 1 ∧ y i (2 * s - 1) = x i 1) := by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [add_zero]
      exact (hx.eventually_trans_middle hy h i).mono fun _ hs => Or.inr hs
    · exact (eventually_gt_nhds (show 1 / 2 < (1 + t) / 2 by linarith)).mono fun _ hs => Or.inl hs

/-- **Row tracks compose.** -/
theorem IsRowTrack.comp {f : P ⟶ Q} {g : Q ⟶ R} (hf : IsRowTrack k θ f)
    (hg : IsRowTrack k θ g) : IsRowTrack k θ (f ≫ g) := by
  obtain ⟨n, x, a, hx, hA, hB, rfl⟩ := hf
  obtain ⟨m, y, b, hy, hA', hD, rfl⟩ := hg
  obtain ⟨rfl, e⟩ := framedPoints_inj (hx.strictMono 1 (right_mem_Icc.2 zero_le_one))
    (hy.strictMono 0 (left_mem_Icc.2 zero_le_one)) (hB.symm.trans hA')
  obtain rfl : a = b := funext fun i => (e i).2
  have hxy : ∀ i, x i 1 = y i 0 := fun i => (e i).1
  have hz := hx.isFramePath.trans hy.isFramePath hxy
  have hz' : IsRowPath (framePathTrans x y) :=
    { isFramePath := hz
      fst_eq := framePathTrans_forall (p := fun u => ∀ i, (u i).1.1 = 1 / 2) hx.fst_eq hy.fst_eq
      right := framePathTrans_forall (p := fun u => ∀ i, (u i).2.2 = 0 ∧ 0 < (u i).2.1) hx.right
        hy.right
      strictMono := framePathTrans_forall (p := fun u => StrictMono fun i => (u i).1.2)
        hx.strictMono hy.strictMono }
  refine ⟨n, framePathTrans x y, a, hz', ?_, ?_,
    frameTrack_trans hx.isFramePath hy.isFramePath hxy hA hB hA' hD _ _⟩
  · simpa only [framePathTrans_zero] using hA
  · simpa only [framePathTrans_one] using hD

variable (k θ)

/-- A row of outgoing points. -/
def IsOutgoing (X : FreeMonoidalCategory (C × Bool)) : Prop :=
  ∀ z ∈ RibbonDiagramB.ends X, z.2 = true

/-- The framed points of a row. -/
def rowFrames (X : FreeMonoidalCategory (C × Bool)) (j : Fin (RibbonDiagramB.ends X).length) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  ((1 / 2, RibbonDiagramB.rowY X j), (1, 0))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- The points of an outgoing row. -/
theorem pts_rowBoundary {X : FreeMonoidalCategory (C × Bool)} (hX : IsOutgoing X) :
    (rowBoundary X).pts =
      framedPoints (rowFrames X) fun j => (RibbonDiagramB.rowEnd X j).1 := by
  ext z
  simp only [rowBoundary, SurfaceBoundary.inclusion, Boundary.toSurface, mem_image,
    RibbonDiagramB.mem_boundary_pts_iff, framedPoints, mem_range]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, Prod.ext rfl (Prod.ext rfl (hX _ (List.getElem_mem _)).symm)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, Prod.ext rfl (Prod.ext rfl (hX _ (List.getElem_mem _)))⟩

variable {k θ}

/-- A morphism whose figure is that of points moving in a row is a row track. -/
theorem IsRowTrack.of_diagram {f : P ⟶ Q} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C}
    {x : Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)} {a : Fin n → C} (hx : IsRowPath x)
    (hA : A.pts = framedPoints (x · 0) a) (hB : B.pts = framedPoints (x · 1) a)
    {S : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) A B} (h : Arrow.mk f = Arrow.mk (homMk k θ S))
    (hS : S.figure = ⨆ i, frameStrand (x i) (a i)) : IsRowTrack k θ f := by
  refine IsRowTrack.of_arrow (h.trans (congrArg Arrow.mk
    (homMk_eq_frameTrack k θ hx.isFramePath hA hB hS))) ?_
  exact ⟨n, x, a, hx, hA, hB, rfl⟩

/-- **Reassociations of rows are row tracks.** -/
theorem isRowTrack_drawn_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (hX : IsOutgoing X) : IsRowTrack k θ (drawn k θ (RibbonDiagramB.struct s)) := by
  have he := RibbonDiagramB.ends_eq_of_hom s
  have hY : IsOutgoing Y := fun z hz => hX z (he ▸ hz)
  have hl : (RibbonDiagramB.ends X).length = (RibbonDiagramB.ends Y).length := by rw [he]
  set N := (RibbonDiagramB.ends X).length
  let m₀ : Fin N → Block := fun j =>
    (RibbonDiagramB.places X)[j.1]'(by rw [RibbonDiagramB.length_places]; exact j.2)
  let m₁ : Fin N → Block := fun j =>
    (RibbonDiagramB.places Y)[j.1]'(by rw [RibbonDiagramB.length_places, ← hl]; exact j.2)
  let e : ℝ → ℝ := smoothStep (1 / 3) (2 / 3)
  let x : Fin N → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun j t =>
    ((Block.slide (m₀ j) (m₁ j) t).app (1 / 2, 1 / 2), (Block.slide (m₀ j) (m₁ j) t).lin (1, 0))
  have hxe : ∀ j t, x j t = ((1 / 2, (1 - e t) * RibbonDiagramB.rowY X j +
      e t * RibbonDiagramB.rowY Y (Fin.cast hl j)), (1, 0)) := fun j t => by
    obtain ⟨h1, h2⟩ := RibbonDiagramB.app_lin_of_mem_places X (m := m₀ j) (List.getElem_mem _)
    obtain ⟨h3, h4⟩ := RibbonDiagramB.app_lin_of_mem_places Y (m := m₁ j) (List.getElem_mem _)
    have ha : (Block.slide (m₀ j) (m₁ j) t).app (1 / 2, 1 / 2) =
        (1 - e t) • (m₀ j).app (1 / 2, 1 / 2) + e t • (m₁ j).app (1 / 2, 1 / 2) := by
      simp only [Block.slide, Block.app, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      module
    have hl' : (Block.slide (m₀ j) (m₁ j) t).lin (1, 0) =
        (1 - e t) • (m₀ j).lin (1, 0) + e t • (m₁ j).lin (1, 0) := by
      simp only [Block.slide, Block.lin, e, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd]
      module
    refine Prod.ext (ha.trans ?_) (hl'.trans ?_)
    · rw [h1, h3]
      refine Prod.ext (by simp; ring) ?_
      show _ = _ * ((m₀ j).app (1 / 2, 1 / 2)).2 + _ * ((m₁ j).app (1 / 2, 1 / 2)).2
      rw [h1, h3]
      simp
    · rw [h2, h4, ← add_smul, sub_add_cancel, one_smul]
  have hx : IsRowPath x := by
    refine IsRowPath.mk' (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun t _ j => by rw [hxe])
      (fun t _ j => by rw [hxe]; exact ⟨rfl, one_pos⟩) fun t _ i j hij => ?_
    · rw [show x j = _ from funext (hxe j)]
      exact (contDiff_const.prodMk (((contDiff_const.sub (contDiff_smoothStep _ _)).mul
        contDiff_const).add ((contDiff_smoothStep _ _).mul contDiff_const))).prodMk contDiff_const
    · filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      rw [hxe, hxe, show e t = e 0 from (smoothStep_of_le (by norm_num) ht.le).trans
        (smoothStep_of_le (by norm_num) (by norm_num)).symm]
    · filter_upwards [eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with t ht
      rw [hxe, hxe, show e t = e 1 from (smoothStep_of_ge (by norm_num) ht.le).trans
        (smoothStep_of_ge (by norm_num) (by norm_num)).symm]
    · simp only [hxe]
      have h1 := RibbonDiagramB.strictMono_rowY X hij
      have h2 := RibbonDiagramB.strictMono_rowY Y
        (show Fin.cast hl i < Fin.cast hl j from hij)
      have := smoothStep_nonneg (1 / 3) (2 / 3) t
      have := smoothStep_le_one (1 / 3) (2 / 3) t
      rcases eq_or_lt_of_le (show 0 ≤ e t by assumption) with h | h
      · simp only [← h]
        simpa using h1
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (by simp only [e]; linarith))
          ((mul_lt_mul_iff_right₀ h).2 h2)
  have hA : (rowBoundary X).pts =
      framedPoints (x · 0) fun j => (RibbonDiagramB.rowEnd X j).1 := by
    rw [pts_rowBoundary hX]
    refine congrArg (framedPoints · _) (funext fun j => ?_)
    rw [hxe, show e 0 = 0 from smoothStep_of_le (by norm_num) (by norm_num)]
    simp [rowFrames]
  have hB : (rowBoundary Y).pts =
      framedPoints (x · 1) fun j => (RibbonDiagramB.rowEnd X j).1 := by
    rw [pts_rowBoundary hY]
    refine ((finCongr hl).surjective.range_comp _).symm.trans (congrArg range (funext fun j => ?_))
    have hx1 : x j 1 = rowFrames Y (Fin.cast hl j) := by
      rw [hxe, show e 1 = 1 from smoothStep_of_ge (by norm_num) (by norm_num)]
      simp [rowFrames]
    simp only [comp_apply]
    rw [hx1]
    simp only [finCongr_apply, RibbonDiagramB.rowEnd, he]
    simp only [Fin.val_cast]
    rfl
  refine ⟨N, x, _, hx, hA, hB, drawn_eq_frameTrack k θ hx.isFramePath hA hB ?_⟩
  have hstrand : ∀ j, frameStrand (x j) (RibbonDiagramB.rowEnd X j).1 =
      ((RibbonDiagramB.point (RibbonDiagramB.rowEnd X j)).tubeFigure
        (Block.slide (m₀ j) (m₁ j))).toSurface := fun j => by
    rw [← toSurface_tubeFigure_point (Block.contDiff_slide _ _), ← hX _ (List.getElem_mem j.2)]
    rfl
  simp only [hstrand]
  show (⨆ z ∈ ((RibbonDiagramB.places X).zip (RibbonDiagramB.places Y)).zip (RibbonDiagramB.ends X),
    (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2)).toSurface = _
  rw [← Figure.toSurface_iSup]
  refine congrArg Figure.toSurface (le_antisymm (iSup₂_le fun z hz => ?_) (iSup_le fun j => ?_))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, RibbonDiagramB.length_places] at hi
    refine le_iSup_of_le (⟨i, (lt_min_iff.1 hi).2⟩ : Fin N) ?_
    simp only [List.getElem_zip, m₀, m₁, RibbonDiagramB.rowEnd, le_refl]
  · refine le_iSup₂_of_le ((m₀ j, m₁ j), RibbonDiagramB.rowEnd X j) ?_ le_rfl
    refine List.mem_iff_getElem.2 ⟨j.1, ?_, ?_⟩
    · simp only [List.length_zip, RibbonDiagramB.length_places, ← hl]
      exact lt_min (lt_min j.2 j.2) j.2
    · simp only [List.getElem_zip, m₀, m₁, RibbonDiagramB.rowEnd]

variable (k θ)

/-- Two morphisms of the skein category of the plane as a morphism of pairs. -/
def pairHom {P Q P' Q' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ P') (g : Q ⟶ Q') :
    (![P, Q] : Fin 2 → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) ⟶ ![P', Q'] :=
  fun i => match i with
    | 0 => f
    | 1 => g

variable {k θ}

theorem pairHom_comp {P Q P' Q' P'' Q'' : SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ P')
    (g : Q ⟶ Q') (f' : P' ⟶ P'') (g' : Q' ⟶ Q'') :
    pairHom k θ f g ≫ pairHom k θ f' g' = pairHom k θ (f ≫ f') (g ≫ g') := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl

/-- Points of a row inside a plane of a pair, at a time of the motion to the halves. -/
theorem isRowPath_pairMap_append {x : Fin 2 → Σ n : ℕ, Fin n → ℝ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : ∀ i, IsRowPath (x i).2) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc0 : ∀ᶠ t in 𝓝 0, c t = c 0) (hc1 : ∀ᶠ t in 𝓝 1, c t = c 1)
    (hhalf : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, pairMap i (c t) ((x i).2 j t).1 ∈ pairHalf i) :
    IsRowPath (Fin.append
      (fun j t => (pairMap 0 (c t) ((x 0).2 j t).1,
        fderiv ℝ (pairMap 0 (c t)) ((x 0).2 j t).1 ((x 0).2 j t).2))
      (fun j t => (pairMap 1 (c t) ((x 1).2 j t).1,
        fderiv ℝ (pairMap 1 (c t)) ((x 1).2 j t).1 ((x 1).2 j t).2))) := by
  let z : ∀ i, Fin (x i).1 → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i j t =>
    (pairMap i (c t) ((x i).2 j t).1,
      fderiv ℝ (pairMap i (c t)) ((x i).2 j t).1 ((x i).2 j t).2)
  have hz : ∀ i j, ContDiff ℝ ∞ (z i j) ∧ (∀ᶠ t in 𝓝 0, z i j t = z i j 0) ∧
      (∀ᶠ t in 𝓝 1, z i j t = z i j 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (z i j t).1.1 = 1 / 2 ∧ (z i j t).2.2 = 0 ∧ 0 < (z i j t).2.1 := by
    intro i j
    refine ⟨?_, ((hc0).and ((hx i).isFramePath.bottom j)).mono fun t ht => ?_,
      ((hc1).and ((hx i).isFramePath.top j)).mono fun t ht => ?_, fun t ht => ?_⟩
    · have hu := (hx i).isFramePath.contDiff j
      exact ((contDiff_pairMap i).comp (f := fun t => (c t, ((x i).2 j t).1))
        (hc.prodMk hu.fst)).prodMk ((((contDiff_pairMap i).comp
          (f := fun q : ℝ × (ℝ × ℝ) => (c q.1, q.2))
          ((hc.comp contDiff_fst).prodMk contDiff_snd)).fderiv hu.fst (by simp)).clm_apply hu.snd)
    · simp only [z, ht.1, ht.2]
    · simp only [z, ht.1, ht.2]
    · have h1 := (hx i).fst_eq t ht j
      obtain ⟨h2, h3⟩ := (hx i).right t ht j
      obtain ⟨h4, r, hr, h5⟩ := pairMap_line i (c t) h1
      have e : ((x i).2 j t).2 = ((x i).2 j t).2.1 • ((1, 0) : ℝ × ℝ) :=
        Prod.ext (by simp) (by simp [h2])
      simp only [z]
      rw [e, map_smul, h5]
      exact ⟨h4, by simp, by simpa using mul_pos h3 hr⟩
  have he : ∀ {p : (ℝ → (ℝ × ℝ) × (ℝ × ℝ)) → Prop}, (∀ i j, p (z i j)) →
      ∀ j, p (Fin.append (z 0) (z 1) j) := fun h =>
    Fin.addCases (fun j => by rw [Fin.append_left]; exact h 0 j)
      fun j => by rw [Fin.append_right]; exact h 1 j
  refine IsRowPath.mk' (he fun i j => (hz i j).1)
    (he (p := fun u => ∀ᶠ t in 𝓝 0, u t = u 0) fun i j => (hz i j).2.1)
    (he (p := fun u => ∀ᶠ t in 𝓝 1, u t = u 1) fun i j => (hz i j).2.2.1)
    (fun t ht => he (p := fun u => (u t).1.1 = 1 / 2) fun i j => ((hz i j).2.2.2 t ht).1)
    (fun t ht => he (p := fun u => (u t).2.2 = 0 ∧ 0 < (u t).2.1) fun i j =>
      ((hz i j).2.2.2 t ht).2) fun t ht => ?_
  have hmono : ∀ i, StrictMono fun j => (z i j t).1.2 := fun i p q hpq => by
    have h := strictMono_pairMap_line i (c t) ((hx i).strictMono t ht hpq)
    simp only [z]
    convert h using 3 <;> exact Prod.ext ((hx i).fst_eq t ht _) rfl
  refine Fin.addCases (fun p => Fin.addCases (fun q hpq => ?_) fun q _ => ?_)
    fun p => Fin.addCases (fun q hpq => ?_) fun q hpq => ?_
  · simp only [Fin.append_left]
    exact hmono 0 (show p < q from hpq)
  · simp only [Fin.append_left, Fin.append_right]
    have h0 : 0 < pairSign 0 * ((z 0 p t).1.2 - 1 / 2) := hhalf 0 p t ht
    have h1 : 0 < pairSign 1 * ((z 1 q t).1.2 - 1 / 2) := hhalf 1 q t ht
    rw [show pairSign 0 = -1 from rfl] at h0
    rw [show pairSign 1 = 1 from rfl] at h1
    show (z 0 p t).1.2 < (z 1 q t).1.2
    linarith
  · exact absurd (show (x 0).1 + (p : ℕ) < (q : ℕ) from hpq) (by omega)
  · simp only [Fin.append_right]
    exact hmono 1 (Fin.lt_def.2 (Nat.lt_of_add_lt_add_left (Fin.lt_def.1 hpq)))

omit [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [Preadditive C]
  [MonoidalPreadditive C] in
theorem iSup_frameStrand_append {m m' : ℕ} (x : Fin m → ℝ → (ℝ × ℝ) × (ℝ × ℝ))
    (y : Fin m' → ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin m → C) (b : Fin m' → C) :
    (⨆ i, frameStrand (Fin.append x y i) (Fin.append a b i)) =
      (⨆ i, frameStrand (x i) (a i)) ⊔ ⨆ i, frameStrand (y i) (b i) := by
  refine le_antisymm (iSup_le ?_) (sup_le (iSup_le fun i => ?_) (iSup_le fun i => ?_))
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · exact le_sup_of_le_left ((congrArg₂ frameStrand (Fin.append_left x y i)
        (Fin.append_left a b i)).le.trans (le_iSup (fun i => frameStrand (x i) (a i)) i))
    · exact le_sup_of_le_right ((congrArg₂ frameStrand (Fin.append_right x y i)
        (Fin.append_right a b i)).le.trans (le_iSup (fun i => frameStrand (y i) (b i)) i))
  · exact le_iSup_of_le (f := fun i => frameStrand (Fin.append x y i) (Fin.append a b i))
      (Fin.castAdd m' i)
      (congrArg₂ frameStrand (Fin.append_left x y i) (Fin.append_left a b i)).ge
  · exact le_iSup_of_le (f := fun i => frameStrand (Fin.append x y i) (Fin.append a b i))
      (Fin.natAdd m i)
      (congrArg₂ frameStrand (Fin.append_right x y i) (Fin.append_right a b i)).ge

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] in
theorem framedPoints_append {m m' : ℕ} (x : Fin m → (ℝ × ℝ) × (ℝ × ℝ))
    (y : Fin m' → (ℝ × ℝ) × (ℝ × ℝ)) (a : Fin m → C) (b : Fin m' → C) :
    framedPoints (Fin.append x y) (Fin.append a b) = framedPoints x a ∪ framedPoints y b := by
  let P : (ℝ × ℝ) × (ℝ × ℝ) → C → TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool :=
    fun u c => (⟨u.1, u.2⟩, c, true)
  have hl : ∀ i, P (Fin.append x y (Fin.castAdd m' i)) (Fin.append a b (Fin.castAdd m' i)) =
      P (x i) (a i) := fun i => congrArg₂ P (Fin.append_left x y i) (Fin.append_left a b i)
  have hr : ∀ i, P (Fin.append x y (Fin.natAdd m i)) (Fin.append a b (Fin.natAdd m i)) =
      P (y i) (b i) := fun i => congrArg₂ P (Fin.append_right x y i) (Fin.append_right a b i)
  ext z
  simp only [framedPoints, mem_union, mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    revert i
    exact Fin.addCases (fun i => Or.inl ⟨i, (hl i).symm⟩) fun i => Or.inr ⟨i, (hr i).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, hl i⟩, ⟨_, hr i⟩]

/-- **Row tracks in the two planes of a pair are a row track.** -/
theorem IsRowTrack.pairJuxtapose_map {P Q : Fin 2 → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)}
    {f : P ⟶ Q} (hf : ∀ i, IsRowTrack k θ (f i)) :
    IsRowTrack k θ ((pairJuxtapose k θ).map f) := by
  choose N x a hx hA hB hfx using hf
  let z : ∀ i, Fin (N i) → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i j t =>
    (pairMap i 0 (x i j t).1, fderiv ℝ (pairMap i 0) (x i j t).1 (x i j t).2)
  have hz : IsRowPath (Fin.append (z 0) (z 1)) :=
    isRowPath_pairMap_append (x := fun i => ⟨N i, x i⟩) hx (c := fun _ => 0) contDiff_const
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
      fun i j t _ => range_pairPlane_le i ((pairPlane i).mem_range _)
  have hd : ∀ i, DifferentiableAt ℝ (pairMap i 0) = fun _ => True := fun i => funext fun p =>
    eq_true (((contDiff_pairMap i).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp) p)
  have himg : ∀ i (u : Fin (N i) → (ℝ × ℝ) × (ℝ × ℝ)),
      (fun e => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (pairPlane i).toFun e.1, e.2)) ''
        framedPoints u (a i) = framedPoints
          (fun j => (pairMap i 0 (u j).1, fderiv ℝ (pairMap i 0) (u j).1 (u j).2)) (a i) := by
    intro i u
    rw [framedPoints, ← range_comp]
    refine congrArg range (funext fun j => Prod.ext (TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (u j).2) mfderiv_eq_fderiv
  let a' := Fin.append (a 0) (a 1)
  have hap : ∀ t, (fun j => Fin.append (z 0) (z 1) j t) = Fin.append (z 0 · t) (z 1 · t) :=
    fun t => funext (Fin.addCases (fun j => by simp) fun j => by simp)
  let A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    SurfaceBoundary.juxtaposeFamily (fun _ => le_top) pairwiseDisjoint_pairPlane fun i =>
      (boundary k θ (P i)).map (pairPlane i).toFun (pairPlane i).range
        (fun p _ => (pairPlane i).mem_range p) (pairPlane i).injective.injOn
        fun p _ => injective_of_det_pos ((pairPlane i).det_pos p)
  let B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    SurfaceBoundary.juxtaposeFamily (fun _ => le_top) pairwiseDisjoint_pairPlane fun i =>
      (boundary k θ (Q i)).map (pairPlane i).toFun (pairPlane i).range
        (fun p _ => (pairPlane i).mem_range p) (pairPlane i).injective.injOn
        fun p _ => injective_of_det_pos ((pairPlane i).det_pos p)
  have hu : ∀ (s : Fin 2 → Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × C × Bool)),
      ⋃ i, s i = s 0 ∪ s 1 := fun s => by
    ext
    simp [mem_iUnion, Fin.exists_fin_two]
  have hA' : A.pts = framedPoints (fun j => Fin.append (z 0) (z 1) j 0) a' := by
    rw [hap, framedPoints_append]
    show (⋃ i, _ '' (boundary k θ (P i)).pts) = _
    simp only [hA, himg]
    exact hu _
  have hB' : B.pts = framedPoints (fun j => Fin.append (z 0) (z 1) j 1) a' := by
    rw [hap, framedPoints_append]
    show (⋃ i, _ '' (boundary k θ (Q i)).pts) = _
    simp only [hB, himg]
    exact hu _
  obtain ⟨S, hS⟩ := hz.isFramePath.exists_diagram hA' hB'
  choose T hT using fun i => (hx i).isFramePath.exists_diagram (hA i) (hB i)
  refine IsRowTrack.of_diagram hz hA' hB' (arrow_mk_juxtaposeFamily_map k θ _ _ _
    (T := fun i => (T i).map (pairPlane i).toFun (pairPlane i).range (pairPlane i).contMDiff
      (fun p _ => (pairPlane i).mem_range p) (pairPlane i).injective.injOn
      fun p _ => (pairPlane i).det_pos p) (fun i => ?_) rfl rfl (S := S) ?_) hS
  · refine (arrow_mk_map_congr _ (congrArg Arrow.mk ((hfx i).trans
      (homMk_eq_frameTrack k θ (hx i).isFramePath (hA i) (hB i) (hT i)).symm))).trans ?_
    exact arrow_mk_eq_of_heq
      (induced_obj k θ _ (pairPlane i).contMDiff (pairPlane i).injective (pairPlane i).det_pos _ _)
      (induced_obj k θ _ (pairPlane i).contMDiff (pairPlane i).injective (pairPlane i).det_pos _ _)
      (induced_map_homMk k θ _ (pairPlane i).contMDiff (pairPlane i).injective
        (pairPlane i).det_pos _ _)
  · rw [hS, iSup_frameStrand_append, iSup_fin_succ, iSup_unique (ι := Fin 1)]
    have key : ∀ i, ((T i).map (pairPlane i).toFun (pairPlane i).range (pairPlane i).contMDiff
        (fun p _ => (pairPlane i).mem_range p) (pairPlane i).injective.injOn
        fun p _ => (pairPlane i).det_pos p).figure = ⨆ j, frameStrand (z i j) (a i j) := fun i => by
      rw [SurfaceDiagram.figure_map, hT, SurfaceFigure.map_iSup]
      refine iSup_congr fun j => ?_
      show (frameStrand (x i j) (a i j)).map ((fun t : ℝ => pairMap i t) 0) = _
      rw [SurfaceFigure.map_eq_across (f := fun t : ℝ => pairMap i t) (t := 0) _
        fun p => (contMDiff_pairMap i 0).mdifferentiableAt (by simp),
        frameStrand_across_levelMap (contDiff_pairMap i) contDiff_const
          ((hx i).isFramePath.contDiff j)]
    exact (congrArg₂ (· ⊔ ·) (key 0) (key 1)).symm

/-- **Rows at the two planes and the row of both.** -/
theorem isRowTrack_pairRows (X : Fin 2 → FreeMonoidalCategory (C × Bool))
    (hX : ∀ i, IsOutgoing (X i)) : IsRowTrack k θ (pairRows k θ X).hom := by
  let u : ∀ i, Fin (RibbonDiagramB.ends (X i)).length → ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun i j _ => rowFrames (X i) j
  let a : ∀ i, Fin (RibbonDiagramB.ends (X i)).length → C :=
    fun i j => (RibbonDiagramB.rowEnd (X i) j).1
  have hu : ∀ i, IsRowPath (u i) := fun i =>
    IsRowPath.mk' (fun j => contDiff_const) (fun j => Eventually.of_forall fun _ => rfl)
      (fun j => Eventually.of_forall fun _ => rfl) (fun t _ j => rfl)
      (fun t _ j => ⟨rfl, one_pos⟩) fun t _ => RibbonDiagramB.strictMono_rowY (X i)
  let z : ∀ i, Fin (RibbonDiagramB.ends (X i)).length → ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun i j t =>
    (pairMap i (traced.time t) (rowFrames (X i) j).1,
      fderiv ℝ (pairMap i (traced.time t)) (rowFrames (X i) j).1 (rowFrames (X i) j).2)
  have hz : IsRowPath (Fin.append (z 0) (z 1)) :=
    isRowPath_pairMap_append (x := fun i => ⟨_, u i⟩) hu traced.contDiff_time
      ((eventually_lt_nhds (show (0 : ℝ) < 1 / 3 by norm_num)).mono fun t ht => by
        rw [traced.time_of_le ht.le, traced.time_zero])
      ((eventually_gt_nhds (show (2 / 3 : ℝ) < 1 by norm_num)).mono fun t ht => by
        rw [traced.time_of_ge ht.le, traced.time_one])
      fun i j t _ => mapsTo_pairMap_openSquare i _
        ⟨show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num, RibbonDiagramB.rowY_mem _ j⟩
  let a' := Fin.append (a 0) (a 1)
  have hcyl : ∀ i, (RibbonDiagramB.boundary (X i)).toSurface.cylinder =
      ⨆ j, frameStrand (u i j) (a i j) :=
    fun i => cylinder_eq_iSup_frameStrand (A := rowBoundary (X i)) (pts_rowBoundary (hX i))
  have himg : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), traced.time t = t →
      (⋃ i, ((isEmbeddingIsotopy_pairMap i).image ht
        (RibbonDiagramB.boundary (X i)).toSurface).pts) =
          framedPoints (fun j => Fin.append (z 0) (z 1) j t) a' := by
    intro t ht htt
    rw [show (fun j => Fin.append (z 0) (z 1) j t) = Fin.append (z 0 · t) (z 1 · t) from
      funext (Fin.addCases (fun j => by simp) fun j => by simp), framedPoints_append]
    have key : ∀ i, ((isEmbeddingIsotopy_pairMap i).image ht
        (RibbonDiagramB.boundary (X i)).toSurface).pts = framedPoints (z i · t) (a i) := fun i => by
      show _ '' (rowBoundary (X i)).pts = _
      rw [pts_rowBoundary (hX i), framedPoints, ← range_comp]
      refine congrArg range (funext fun j => Prod.ext (TotalSpace.ext ?_ (heq_of_eq ?_)) rfl)
      · simp only [z, htt]; rfl
      · simp only [z, htt]
        exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (rowFrames (X i) j).2) mfderiv_eq_fderiv
    ext
    simp [mem_iUnion, Fin.exists_fin_two, key]
  let A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    SurfaceBoundary.juxtaposeFamily (fun _ => le_top) pairwise_disjoint_pairHalf fun i =>
      (isEmbeddingIsotopy_pairMap i).image (left_mem_Icc.2 zero_le_one)
        (RibbonDiagramB.boundary (X i)).toSurface
  let B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C :=
    SurfaceBoundary.juxtaposeFamily (fun _ => le_top) pairwise_disjoint_pairHalf fun i =>
      (isEmbeddingIsotopy_pairMap i).image (right_mem_Icc.2 zero_le_one)
        (RibbonDiagramB.boundary (X i)).toSurface
  have hA' : A.pts = _ := himg 0 (left_mem_Icc.2 zero_le_one) traced.time_zero
  have hB' : B.pts = _ := himg 1 (right_mem_Icc.2 zero_le_one) traced.time_one
  obtain ⟨S, hS⟩ := hz.isFramePath.exists_diagram hA' hB'
  refine IsRowTrack.of_diagram hz hA' hB' (arrow_mk_pairRows_hom k θ X (A := A) (B := B) rfl rfl
      ?_) hS
  rw [hS, iSup_frameStrand_append, iSup_fin_succ, iSup_unique (ι := Fin 1)]
  have key : ∀ i, (RibbonDiagramB.boundary (X i)).toSurface.cylinder.across
      (levelMap (pairMap i) traced.time id) = ⨆ j, frameStrand (z i j) (a i j) := fun i => by
    rw [hcyl, SurfaceFigure.across_iSup]
    exact iSup_congr fun j =>
      frameStrand_across_levelMap (contDiff_pairMap i) traced.contDiff_time contDiff_const _
  exact (congrArg₂ (· ⊔ ·) (key 0) (key 1)).symm

end SkeinCat

end RibbonGraphB

end
