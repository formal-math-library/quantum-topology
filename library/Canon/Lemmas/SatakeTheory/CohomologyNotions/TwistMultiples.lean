import Canon.Lemmas.ClassicalLanglands.ChernClass.Product
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoChartsSpan
import Canon.Lemmas.SatakeTheory.CohomologyNotions.ProjectiveLineTwist

/-!
# The first Chern class of the twisting sheaves

The line bundle of the product of two systems of transition functions has the sum of the first Chern
classes. So `c₁(𝒪(m)) = m c₁(𝒪(1))` on every scheme with projective chart data. On the projective
line the class of `𝒪(1)` spans the second cohomology.

## Main results

* `SatakeTheory.isFrame_of_local`: frames may be recognised locally.
* `SatakeTheory.isFramePairing_of_local`: pairings of line bundles.
* `SatakeTheory.chernClass_module_mul`: products of transition functions.
* `SatakeTheory.chernClass_twist`: the twisting sheaves.
* `SatakeTheory.bijective_smul_chernClass_twist`: the projective line.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry ClassicalLanglands
  Scheme.Modules TransitionCocycle

attribute [local instance] sectionsAlgebra

namespace SatakeTheory

section Pairing

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {L L' L'' : X.left.Modules}

/-- A section is a frame when it is one near every point. -/
theorem isFrame_of_local {V : X.left.Opens} {e : Γ(L, V)}
    (he : ∀ x ∈ V, ∃ (W : X.left.Opens) (h : W ≤ V), x ∈ W ∧
      IsFrame L (L.presheaf.map (homOfLE h).op e)) : IsFrame L e := by
  intro W hW
  choose N hN hxN hf using he
  let T : W → X.left.Opens := fun x => W ⊓ N x.1 (hW x.2)
  have hT : W ≤ iSup T := fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hx, hxN x (hW hx)⟩
  let F : TopCat.Sheaf Ab X.left := ⟨_, L.isSheaf⟩
  have hbij : ∀ (x : W) (S : X.left.Opens) (h : S ≤ T x), Function.Bijective fun a : Γ(X.left, S) =>
      a • L.presheaf.map (homOfLE (h.trans (inf_le_left.trans hW))).op e := fun x S h => by
    have := hf x.1 (hW x.2) S (h.trans inf_le_right)
    simpa only [map_map_sections] using this
  have hres : ∀ {S S' : X.left.Opens} (h : S' ≤ S) (hS : S ≤ V) (a : Γ(X.left, S)),
      L.presheaf.map (homOfLE h).op (a • L.presheaf.map (homOfLE hS).op e) =
        restrictSections X h a • L.presheaf.map (homOfLE (h.trans hS)).op e := fun h hS a => by
    rw [Scheme.Modules.map_smul, map_map_sections]
    rfl
  constructor
  · intro a b hab
    refine X.left.sheaf.eq_of_locally_eq' T W (fun x => homOfLE inf_le_left) hT _ _ fun x =>
      (hbij x (T x) le_rfl).1 ?_
    exact (hres inf_le_left hW a).symm.trans
      ((congrArg (L.presheaf.map (homOfLE _).op) hab).trans (hres inf_le_left hW b))
  · intro s
    choose a ha using fun x => (hbij x (T x) le_rfl).2 (L.presheaf.map (homOfLE inf_le_left).op s)
    obtain ⟨b, hb, -⟩ := X.left.sheaf.existsUnique_gluing' T W (fun x => homOfLE inf_le_left) hT a
      fun x y => (hbij x (T x ⊓ T y) inf_le_left).1 <| by
        have h : ∀ x : W, T x ≤ V := fun x => inf_le_left.trans hW
        refine (hres inf_le_left (h x) (a x)).symm.trans (Eq.trans ?_
          (hres inf_le_right (h y) (a y)))
        refine (congrArg (L.presheaf.map (homOfLE _).op) (ha x)).trans (Eq.trans ?_
          (congrArg (L.presheaf.map (homOfLE _).op) (ha y)).symm)
        rw [map_map_sections, map_map_sections]
    refine ⟨b, F.eq_of_locally_eq' T W (fun x => homOfLE inf_le_left) hT _ _ fun x => ?_⟩
    refine (hres inf_le_left hW b).trans (Eq.trans ?_ (ha x))
    exact congrArg (· • _) (hb x)

/-- A unit times a frame is a frame. -/
theorem isFrame_units_smul {V : X.left.Opens} {e : Γ(L, V)}
    (he : IsFrame L e) (u : Γ(X.left, V)ˣ) : IsFrame L ((u : Γ(X.left, V)) • e) := fun W hW => by
  have hu : IsUnit (restrictSections X hW (u : Γ(X.left, V))) := u.isUnit.map _
  convert (he W hW).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu) using 2 with a
  rw [Function.comp_apply, Scheme.Modules.map_smul, smul_smul]
  rfl

variable {β : ∀ V : X.left.Opens, Γ(L, V) → Γ(L', V) → Γ(L'', V)}

/-- A natural and homogeneous pairing takes frames to frames if it does so once near every point. -/
theorem isFramePairing_of_local
    (hmap : ∀ {V W : X.left.Opens} (h : W ≤ V) (a : Γ(L, V)) (b : Γ(L', V)),
      L''.presheaf.map (homOfLE h).op (β V a b) =
        β W (L.presheaf.map (homOfLE h).op a) (L'.presheaf.map (homOfLE h).op b))
    (hsmul : ∀ {V : X.left.Opens} (r s : Γ(X.left, V)) (a : Γ(L, V)) (b : Γ(L', V)),
      β V (r • a) (s • b) = (r * s) • β V a b)
    (h : ∀ x : X.left, ∃ (U : X.left.Opens) (a : Γ(L, U)) (b : Γ(L', U)),
      x ∈ U ∧ IsFrame L a ∧ IsFrame L' b ∧ IsFrame L'' (β U a b)) : IsFramePairing β where
  map_apply := hmap
  smul_smul_apply := hsmul
  isFrame {V} a b ha hb := isFrame_of_local fun x hx => by
    obtain ⟨U, a₀, b₀, hxU, ha₀, hb₀, h₀⟩ := h x
    refine ⟨V ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
    obtain ⟨r, hr⟩ := (ha₀.map (inf_le_right : V ⊓ U ≤ U)).exists_unit (ha.map inf_le_left)
    obtain ⟨s, hs⟩ := (hb₀.map (inf_le_right : V ⊓ U ≤ U)).exists_unit (hb.map inf_le_left)
    rw [hmap, hr, hs, hsmul, ← hmap]
    exact isFrame_units_smul (h₀.map inf_le_right) (r * s)

end Pairing

section Transition

variable {ι : Type}

/-- The products of the components of two sections are the components of a section. -/
theorem exists_coordinate_mul {Y : Scheme.{u}} {U : ι → Y.Opens} {C C' C'' : TransitionCocycle U}
    (h : ∀ i j, C.g i j * C'.g i j = C''.g i j) {W : Y.Opens}
    (a : Γ(C.module, W)) (b : Γ(C'.module, W)) : ∃ σ : Γ(C''.module, W), ∀ j,
      coordinate σ j = toFunctions (coordinate a j) * toFunctions (coordinate b j) := by
  refine exists_coordinate_eq _ fun i j => ?_
  let r₀ := (Y.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ⊓ W ≤ U i ⊓ U j)).op).hom
  let r₁ := (Y.presheaf.map (homOfLE (inf_le_inf_right W (inf_le_right : U i ⊓ U j ≤ _))).op).hom
  let r₂ := (Y.presheaf.map (homOfLE (inf_le_inf_right W (inf_le_left : U i ⊓ U j ≤ _))).op).hom
  have ha : r₀ (C.g i j) * r₁ (toFunctions (coordinate a j)) = r₂ (toFunctions (coordinate a i)) :=
    coordinate_transition a i j
  have hb : r₀ (C'.g i j) * r₁ (toFunctions (coordinate b j)) =
    r₂ (toFunctions (coordinate b i)) := coordinate_transition b i j
  change r₀ (C''.g i j) * r₁ (toFunctions (coordinate a j) * toFunctions (coordinate b j)) =
    r₂ (toFunctions (coordinate a i) * toFunctions (coordinate b i))
  rw [← h, map_mul, map_mul, map_mul, mul_mul_mul_comm, ha, hb]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : ι → X.left.Opens} {C C' C'' : TransitionCocycle U}

/-- **The line bundle of a product of transition functions has the sum of the classes.** -/
theorem chernClass_module_mul (hU : ⨆ j, U j = ⊤) (h : ∀ i j, C.g i j * C'.g i j = C''.g i j)
    (hL : HasFrames C.module) (hL' : HasFrames C'.module) (hL'' : HasFrames C''.module) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X C''.module hL'' = chernClass X C.module hL + chernClass X C'.module hL' := by
  choose β hβ using fun (V : X.left.Opens) (a : Γ(C.module, V)) (b : Γ(C'.module, V)) =>
    exists_coordinate_mul h a b
  refine chernClass_eq_add (β := β) (isFramePairing_of_local (fun {V W} hW a b => ?_)
    (fun {V} r s a b => ?_) fun x => ?_) hL hL' hL''
  · refine coordinate_ext fun i => (coordinate_res hW _ i).trans ?_
    rw [hβ, hβ]
    let r := (X.left.presheaf.map (homOfLE (inf_le_inf_left (U i) hW)).op).hom
    exact (map_mul r _ _).trans
      (congrArg₂ (· * ·) (coordinate_res hW a i).symm (coordinate_res hW b i).symm)
  · refine coordinate_ext fun i => Eq.trans ?_ (coordinate_smul _ _ i).symm
    rw [hβ, hβ, coordinate_smul, coordinate_smul, map_mul]
    exact mul_mul_mul_comm (G := Γ(X.left, U i ⊓ V)) _ _ _ _
  · obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top x))
    refine ⟨U j, C.generator j, C'.generator j, hj, fun _ hW => C.bijective_smul_generator hW,
      fun _ hW => C'.bijective_smul_generator hW, ?_⟩
    have : β (U j) (C.generator j) (C'.generator j) = C''.generator j := coordinate_ext fun i => by
      rw [hβ, coordinate_generator, coordinate_generator, coordinate_generator]
      exact h i j
    rw [this]
    exact fun _ hW => C''.bijective_smul_generator hW

variable (D : ProjectiveChartData X.hom) (m : ℕ)

/-- **The first Chern class of `𝒪(m)` is `m` times the one of `𝒪(1)`.** -/
theorem chernClass_twist :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (D.twist m) (hasFrames_twist D m) =
      m • chernClass X (D.twist 1) (hasFrames_twist D 1) := by
  have key := fun m n => chernClass_module_mul (C := D.twistCocycle m) (C' := D.twistCocycle n)
    (C'' := D.twistCocycle (m + n)) D.iSup_chart (fun i j => by
      simp only [ProjectiveChartData.twistCocycle, ← map_mul, pow_add]) (hasFrames_twist D m)
    (hasFrames_twist D n) (hasFrames_twist D (m + n))
  induction m with
  | zero => exact (add_eq_left.1 (key 0 0).symm).trans (zero_smul _ _).symm
  | succ m ih => rw [succ_nsmul, ← ih, ← key m 1]

omit [CharZero k] in
/-- The sheaves `𝒪(-m)` are line bundles. -/
theorem hasFrames_negTwist : HasFrames (D.negTwist m) := fun x => by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 (D.iSup_chart.ge (Opens.mem_top x))
  exact ⟨_, hj, _, fun _ hW => (D.negTwistCocycle m).bijective_smul_generator hW⟩

/-- **The first Chern class of `𝒪(-m)` is minus the one of `𝒪(m)`.** -/
theorem chernClass_negTwist :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    chernClass X (D.negTwist m) (hasFrames_negTwist D m) =
      -chernClass X (D.twist m) (hasFrames_twist D m) := by
  refine eq_neg_of_add_eq_zero_right ((chernClass_module_mul (C := D.twistCocycle m)
    (C' := D.negTwistCocycle m) (C'' := D.twistCocycle 0) D.iSup_chart (fun i j => ?_)
    (hasFrames_twist D m) (hasFrames_negTwist D m) (hasFrames_twist D 0)).symm.trans
      ((chernClass_twist D 0).trans (zero_smul _ _)))
  simp only [ProjectiveChartData.twistCocycle, ProjectiveChartData.negTwistCocycle, map_pow,
    ← mul_pow, D.ratio_mul_res, D.ratio_self, map_one, one_pow, pow_zero]

end Transition

/-- **On the projective line the first Chern class of `𝒪(m)` spans the second cohomology** for
`m ≠ 0`. -/
theorem bijective_smul_chernClass_twist (k : Type u) [Field k] [CharZero k] {m : ℕ} (hm : m ≠ 0) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf (projectiveLine k))
    Function.Bijective fun a : k => a • chernClass (projectiveLine k)
      ((projectiveLineCharts k).twist m) (hasFrames_twist (projectiveLineCharts k) m) := by
  let D := projectiveLineCharts k
  let o : D.index := (0 : Fin 2)
  let l : D.index := (1 : Fin 2)
  have e0 : chartFunctions k 0 Polynomial.X = D.ratio o l := chartFunctions_X k 0
  have e1 : chartFunctions k 1 Polynomial.X = D.ratio l o := chartFunctions_X k 1
  have h0 : D.chart o ⊓ D.chart l ≤ D.chart o := inf_le_left
  have h1 : D.chart o ⊓ D.chart l ≤ D.chart l := inf_le_right
  refine ⟨smul_left_injective k (chernClass_twist_ne_zero k hm),
    exists_smul_chernClass_eq_of_two_charts (D.isAffineOpen_chart o) (D.isAffineOpen_chart l) ?_
      (chartFunctions k 0) (chartFunctions k 1) ?_ ?_ ?_ _ (isFrame_twistGenerator D m o)
      (isFrame_twistGenerator D m l) hm ?_⟩
  · refine top_le_iff.1 (D.iSup_chart.ge.trans (iSup_le fun j => ?_))
    match j with
    | (0 : Fin 2) => exact le_sup_left
    | (1 : Fin 2) => exact le_sup_right
  · exact (D.basicOpen_ratio o l).symm.trans (congrArg _ e0.symm)
  · exact (inf_comm _ _).trans ((D.basicOpen_ratio l o).symm.trans (congrArg _ e1.symm))
  · exact (congrArg₂ (· * ·) (congrArg (restrictSections _ h1) e1)
      (congrArg (restrictSections _ h0) e0)).trans
        ((D.ratio_mul_res h1 h0 l).trans (by rw [D.ratio_self, map_one]))
  · refine (D.res_twistGenerator m h0 h1).trans (congrArg (· • _) ?_)
    exact (map_pow (restrictSections (projectiveLine k) h0) _ m).trans
      (congrArg (fun z => restrictSections (projectiveLine k) h0 z ^ m) e0.symm)

end SatakeTheory

end
