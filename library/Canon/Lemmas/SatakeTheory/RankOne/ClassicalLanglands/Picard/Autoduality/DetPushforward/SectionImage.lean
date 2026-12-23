import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Sheaf.Invertible

/-!
# The determinant of cohomology of a module supported on a section

For a section `i` of the projection `X × S → S` and a line bundle `N` on `S`, the direct image
`i_* N` has, over a small affine open of `S`, the resolution by a free module of rank one in
degree `0` given by a generator of `N`. Hence its determinant of cohomology is `N`.

## Main statements

* `AlgebraicGeometry.DetCohomology.isQuasiIso_sectionFrame`.
* `AlgebraicGeometry.DetCohomology.exists_resolution_sectionImage`.
* `AlgebraicGeometry.DetCohomology.nonempty_detCohomology_sectionImage_iso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.DetCohomology
open _root_.DetCohomology Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {i : S.left ⟶ DetCohomology.Total f S}
  (hi : i ≫ pullback.snd f S.hom = 𝟙 _) {N : S.left.Modules} {W : S.left.Opens}

include hi in
/-- A section meets `U × W` only over `W`. -/
theorem preimage_box_le (U : X.Opens) (W : S.left.Opens) : i ⁻¹ᵁ box f S U W ≤ W := fun x hx => by
  have h : (i ≫ pullback.snd f S.hom) x ∈ W := hx.2
  rw [hi] at h
  exact h

include hi in
/-- Where a section lies over `U` it lies in `U × W`. -/
theorem le_preimage_box {U : X.Opens} (hU : W ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U) :
    W ≤ i ⁻¹ᵁ box f S U W := fun x hx => by
  refine ⟨hU hx, ?_⟩
  change (i ≫ pullback.snd f S.hom) x ∈ W
  rwa [hi]

include hi in
/-- Functions on `W` act on the direct image along a section as on the module itself. -/
theorem appLE_snd_comp (U : X.Opens) (r : Γ(S.left, W)) :
    i.app (box f S U W) ((pullback.snd f S.hom).appLE W (box f S U W) (box_le_preimage U W) r) =
      S.left.presheaf.map (homOfLE (preimage_box_le hi U W)).op r := by
  rw [i.app_eq_appLE, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE]
  have key : ∀ (g : S.left ⟶ S.left) (hg : g = 𝟙 _) (A : S.left.Opens) (h : A ≤ g ⁻¹ᵁ W)
      (h' : A ≤ W), g.appLE W A h r = S.left.presheaf.map (homOfLE h').op r := by
    rintro g rfl A h h'
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    rfl
  exact key _ hi _ _ _

/-- The frame of rank one in degree `0` of a section of a module on the base. -/
def sectionFrame (e : Γ(N, W)) : Frame ((Scheme.Modules.pushforward i).obj N) W where
  rank₀ := 1
  rank₁ := 0
  d := 0
  gen₀ _ U := (show Γ(N, i ⁻¹ᵁ box f S U.1 W) from N.res (preimage_box_le hi U.1 W) e)
  gen₁ := Fin.elim0

include hi in
/-- The frame of a section restricts to the frame of its restriction. -/
theorem sectionFrame_restrict (e : Γ(N, W)) {W' : S.left.Opens} (h : W' ≤ W) :
    (sectionFrame hi e).restrict h = sectionFrame hi (N.res h e) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun j => j.elim0)) ?_
    (heq_of_eq (funext fun j => j.elim0))
  refine heq_of_eq (funext fun j => funext fun U => ?_)
  refine (res_res (M := N) (preimage_box_le hi U.1 W) (i.preimage_mono (box_mono le_rfl h)) e).trans
    (res_res (M := N) h (preimage_box_le hi U.1 W') e).symm

include hi in
/-- A generator over an open on which the section lies in an affine open of the curve gives a
quasi-isomorphism to the Čech complex of the direct image. -/
theorem isQuasiIso_sectionFrame {U : X.affineOpens} (hU : W ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U.1)
    {e : Γ(N, W)} (he : IsGenerator N e) : (sectionFrame hi e).IsQuasiIso := by
  have hWU : W ≤ i ⁻¹ᵁ box f S U.1 W := le_preimage_box hi hU
  have hsub : ∀ U' : X.Opens, i ⁻¹ᵁ box f S U' W ≤ i ⁻¹ᵁ box f S (U.1 ⊓ U') W := fun U' x hx =>
    ⟨⟨(hWU (preimage_box_le hi U' W hx)).1, hx.1⟩, hx.2⟩
  have hact : ∀ (U' : X.Opens) (r : Γ(S.left, W)) (m : Γ(N, i ⁻¹ᵁ box f S U' W)),
      (show Γ(N, i ⁻¹ᵁ box f S U' W) from act (E := (Scheme.Modules.pushforward i).obj N) r m) =
        S.left.presheaf.map (homOfLE (preimage_box_le hi U' W)).op r • m := fun U' r m =>
    congrArg (fun a : Γ(S.left, i ⁻¹ᵁ box f S U' W) => a • m) (appLE_snd_comp hi U' r)
  have hc₀ : ∀ (x : Fin 1 → Γ(S.left, W)) (U' : X.affineOpens),
      (show Γ(N, i ⁻¹ᵁ box f S U'.1 W) from combination₀ (sectionFrame hi e).gen₀ x U') =
        N.res (preimage_box_le hi U'.1 W) (x 0 • e) := fun x U' => by
    refine (Fin.sum_univ_one _).trans ?_
    rw [res_smul]
    exact hact U'.1 (x 0) _
  refine ⟨fun j => j.elim0, fun j => ?_, fun (x : Fin 1 → Γ(S.left, W)) _ hx => ?_, fun c hc => ?_,
    fun y c _ => ?_,
    fun s hs => ?_⟩
  · funext U' U''
    refine sub_eq_zero.2 ?_
    exact (res_res (M := N) (preimage_box_le hi U''.1 W)
      (i.preimage_mono (box_mono inf_le_right le_rfl)) e).trans
      (res_res (M := N) (preimage_box_le hi U'.1 W)
        (i.preimage_mono (box_mono inf_le_left le_rfl)) e).symm
  · have h : N.res hWU (N.res (preimage_box_le hi U.1 W) (x 0 • e)) = 0 :=
      (congrArg (N.res hWU) ((hc₀ x U).symm.trans (congrFun hx U))).trans
        (map_zero (N.presheaf.map (homOfLE hWU).op).hom)
    rw [res_res, res_self] at h
    refine funext fun (j : Fin 1) => ?_
    rw [Fin.eq_zero j]
    change x 0 = 0
    exact (he W le_rfl).1 (by simpa only [res_self, zero_smul] using h)
  · let cN : ∀ U' : X.affineOpens, Γ(N, i ⁻¹ᵁ box f S U'.1 W) := c
    obtain ⟨r, hr⟩ := (he W le_rfl).2 (N.res hWU (cN U))
    refine ⟨fun _ => r, funext fun j => j.elim0, funext fun U' => (hc₀ _ U').trans ?_⟩
    simp only [res_self] at hr
    show N.res (preimage_box_le hi U'.1 W) (r • e) = cN U'
    have h : N.res (i.preimage_mono (box_mono inf_le_right le_rfl)) (cN U') =
        N.res (i.preimage_mono (box_mono (U := U.1) inf_le_left le_rfl)) (cN U) :=
      sub_eq_zero.1 (congrFun (congrFun hc U) U')
    replace h := congrArg (N.res (hsub U'.1)) h
    simp only [res_res, res_self] at h
    rw [hr, res_res]
    exact h.symm
  · exact ⟨0, funext fun j => j.elim0⟩
  · let sN : ∀ U' U'' : X.affineOpens, Γ(N, i ⁻¹ᵁ box f S (U'.1 ⊓ U''.1) W) := s
    refine ⟨0, fun U' => N.res (hsub U'.1) (sN U U'), funext₂ fun U' U'' => ?_⟩
    refine Eq.trans ?_ (zero_add _).symm
    have hle : i ⁻¹ᵁ box f S (U'.1 ⊓ U''.1) W ≤ i ⁻¹ᵁ box f S (U.1 ⊓ U'.1 ⊓ U''.1) W :=
      fun x hx => ⟨⟨⟨(hWU (preimage_box_le hi _ W hx)).1, hx.1.1⟩, hx.1.2⟩, hx.2⟩
    have h : N.res (hle.trans (i.preimage_mono (box_mono
          (le_inf (inf_le_left.trans inf_le_left) inf_le_right) le_rfl))) (sN U U'') =
        N.res (hle.trans (i.preimage_mono (box_mono inf_le_left le_rfl))) (sN U U') +
          N.res (hle.trans (i.preimage_mono (box_mono
            (le_inf (inf_le_left.trans inf_le_right) inf_le_right) le_rfl))) (sN U' U'') := by
      refine ((res_res (M := N) _ hle _).symm.trans (congrArg (N.res hle) (hs U U' U''))).trans ?_
      exact (map_add (N.presheaf.map (homOfLE hle).op).hom _ _).trans
        (congrArg₂ (· + ·) (res_res (M := N) _ hle _) (res_res (M := N) _ hle _))
    change sN U' U'' = N.res (i.preimage_mono (box_mono inf_le_right le_rfl))
        (N.res (hsub U''.1) (sN U U'')) -
      N.res (i.preimage_mono (box_mono inf_le_left le_rfl)) (N.res (hsub U'.1) (sN U U'))
    simp only [res_res, res_self] at h ⊢
    rw [h]
    exact (add_sub_cancel_left (N.res _ (sN U U')) (sN U' U'')).symm

variable {V : S.left.affineOpens}

/-- The resolution of the direct image along a section given by a generator. -/
def sectionResolution {U : X.affineOpens} (hU : V.1 ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U.1)
    {e : Γ(N, V.1)} (he : IsGenerator N e) :
    Resolution ((Scheme.Modules.pushforward i).obj N) V where
  toFrame := sectionFrame hi e
  isQuasiIso W' h := by
    rw [sectionFrame_restrict]
    exact isQuasiIso_sectionFrame hi (h.trans hU) (he.res h)

include hi in
/-- Near every point of the base the direct image of a line bundle along a section has a
resolution. -/
theorem exists_resolution_sectionImage (hN : N.IsInvertible) (x : S.left) :
    ∃ V : S.left.affineOpens, x ∈ V.1 ∧
      Nonempty (Resolution ((Scheme.Modules.pushforward i).obj N) V) := by
  obtain ⟨O, hxO, e, he⟩ := hN.exists_isGenerator x
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ ((i ≫ pullback.fst f S.hom) x))
      isOpen_univ
  obtain ⟨W, hW, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
    (show x ∈ O ⊓ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U from ⟨hxO, hxU⟩)
  exact ⟨⟨W, hW⟩, hxW, ⟨sectionResolution hi (U := ⟨U, hU⟩) (hWO.trans inf_le_right)
    (he.res (hWO.trans inf_le_left))⟩⟩

include hi in
/-- The resolutions of two generators differ by the function relating the generators. -/
theorem isTransition_sectionFrame {e e' : Γ(N, W)} {r : Γ(S.left, W)} (hr : IsUnit r)
    (h : e' = r • e) : IsTransition (sectionFrame hi e') (sectionFrame hi e) r := by
  refine ⟨fun _ _ => r, 0, Fin.elim0, ⟨Matrix.ext fun j => j.elim0, fun j => funext fun U => ?_,
    fun j => j.elim0⟩, ?_⟩
  · refine (Fin.sum_univ_one _).trans (Eq.trans ?_ (add_zero _).symm)
    refine Eq.trans ?_ (congrArg (N.res (preimage_box_le hi U.1 W)) h).symm
    rw [res_smul]
    exact congrArg (fun a : Γ(S.left, i ⁻¹ᵁ box f S U.1 W) =>
      a • N.res (preimage_box_le hi U.1 W) e) (appLE_snd_comp hi U.1 r)
  · refine ⟨Matrix.ext fun j => j.elim0, rfl, 0, 0, Matrix.ext fun j => j.elim0, hr, ?_⟩
    change r = (-1) ^ (0 * _) * (coneBlock (m₀ := 1) (n₀ := 1) (n₁ := 0) (m₁ := 0)
      (fun _ _ => r) 0 0 0 rfl).det
    rw [zero_mul, pow_zero, one_mul]
    exact (Matrix.det_fin_one (coneBlock (m₀ := 1) (n₀ := 1) (n₁ := 0) (m₁ := 0)
      (fun _ _ => r) 0 0 0 rfl)).symm

include hi in
/-- The determinant of cohomology of the direct image of a line bundle along a section is that
line bundle. -/
theorem nonempty_detCohomology_sectionImage_iso (hN : N.IsInvertible) :
    Nonempty (detCohomology f S ((Scheme.Modules.pushforward i).obj N) ≅ N) := by
  have h : ∀ x : S.left, ∃ (V : S.left.affineOpens) (_ : x ∈ V.1) (U : X.affineOpens)
      (_ : V.1 ≤ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U.1) (e : Γ(N, V.1)), IsGenerator N e := fun x => by
    obtain ⟨O, hxO, e, he⟩ := hN.exists_isGenerator x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ ((i ≫ pullback.fst f S.hom) x)) isOpen_univ
    obtain ⟨W, hW, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens
      (show x ∈ O ⊓ (i ≫ pullback.fst f S.hom) ⁻¹ᵁ U from ⟨hxO, hxU⟩)
    exact ⟨⟨W, hW⟩, hxW, ⟨U, hU⟩, hWO.trans inf_le_right, _, he.res (hWO.trans inf_le_left)⟩
  choose V hxV U hU e he using h
  let b := fun x => sectionResolution hi (hU x) (he x)
  refine ⟨(existsUnique_iso_of_generators
    (M := detCohomology f S ((Scheme.Modules.pushforward i).obj N)) (N := N)
    (V := fun x => (V x).1) (e := fun x => generator (b x) le_rfl) (e' := e)
    (top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩)
    (fun x => isGenerator_generator (b x)) he ?_).exists.choose⟩
  · intro x y z hz
    obtain ⟨W', hW', hzW', hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hz
    have hx : W' ≤ (V x).1 := hle.trans inf_le_left
    have hy : W' ≤ (V y).1 := hle.trans inf_le_right
    obtain ⟨c, hc⟩ := (he y W' hy).2 (N.res hx (e x))
    obtain ⟨d, hd⟩ := (he x W' hx).2 (N.res hy (e y))
    dsimp only at hc hd
    have hcd : d * c = 1 := (he y W' hy).1 (by
      simp only [one_smul, mul_smul, hc, hd])
    refine ⟨W', hle, c, hzW', Subtype.ext (funext₂ fun p a => ?_), hc.symm⟩
    change transition ((b x).restrict (p.2.trans hx)).res a.res =
      resFun p.2 c * transition ((b y).restrict (p.2.trans hy)).res a.res
    rw [← transition_mul ((b y).restrict (p.2.trans hy)).res
      ((b x).restrict (p.2.trans hx)).res a.res,
      ← mul_assoc]
    refine (congrArg (· * transition ((b x).restrict (p.2.trans hx)).res a.res) ?_).trans
      (one_mul _) |>.symm
    rw [← eq_transition_of_isTransition ((b y).restrict (p.2.trans hy)).isQuasiIso_self
      ((b x).restrict (p.2.trans hx)).isQuasiIso_self (δ := resFun p.2 d) ?_,
      ← map_mul, mul_comm c d, hcd, map_one]
    change IsTransition ((sectionFrame hi (e y)).restrict (p.2.trans hy))
      ((sectionFrame hi (e x)).restrict (p.2.trans hx)) _
    rw [sectionFrame_restrict, sectionFrame_restrict]
    refine isTransition_sectionFrame hi ((IsUnit.of_mul_eq_one _ hcd).map _) ?_
    rw [← res_res (M := N) hy p.2, ← hd, res_smul, res_res]

end SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology
