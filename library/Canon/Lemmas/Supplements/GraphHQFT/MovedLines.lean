/-
Graphs over the circle coloured by lines that its fundamental group moves.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.SeamGraph
import Canon.Lemmas.FundamentalGroup.Circle

/-!
# Lines that the fundamental group of the circle moves

The fundamental group of the circle acts on lines labelled by rational numbers, and its generator
doubles the labels.  Graphs over the circle without coupons are coloured by these lines.

## Main definitions

* `Supplements.GraphHQFT.movedLines`: the lines as a crossed category.
* `Supplements.GraphHQFT.alongTracks`: the colouring with a given label along chosen tracks.

## Main results

* `Supplements.GraphHQFT.exists_winding`: an arc in a cylinder over the torus with a loop that
  winds once around the circle.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open DefectTQFT.SurfaceModel (torusX)
open scoped Manifold

universe v w'

noncomputable section

namespace Supplements.GraphHQFT

section Elements

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {P : GGraph X x} (g : P.mapClass.Rep)

/-- The element of a detour is read off any map in the class. -/
theorem elem_eq_map {p q : P.Point} (β : P.Detour p q) : GGraph.elem φ β =
    φ (.op (FundamentalGroup.fromPath
      ((β.map g.1.1).cast (g.1.2 p.1 p.2).symm (g.1.2 q.1 q.2).symm))) :=
  congrArg (Quotient.lift _ _) g.2.symm

/-- The element of a composite detour is the product of the elements. -/
theorem elem_trans {p q r : P.Point} (β : P.Detour p q) (δ : P.Detour q r) :
    GGraph.elem φ (p := p) (q := r) (β.trans δ) = GGraph.elem φ β * GGraph.elem φ δ := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep P.mapClass
  let g : P.mapClass.Rep := ⟨g, hg⟩
  rw [elem_eq_map φ g, elem_eq_map φ g, elem_eq_map φ g, ← map_mul]
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ))))
    (Path.ext (funext fun s => ?_))
  simp [Path.trans_apply]

theorem elem_refl (p : P.Point) : GGraph.elem φ (p := p) (q := p) (.refl p.1) = 1 := by
  have h := elem_trans φ (p := p) (q := p) (r := p) (.refl p.1) (.refl p.1)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact mul_eq_left.1 h.symm

end Elements

/-- The automorphism that doubles the labels. -/
def double : MulAut (Multiplicative ℚ) :=
  AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv ℚ (Units.mk0 (2 : ℚ) two_ne_zero))

theorem double_ofAdd (u : ℚ) : zpowersHom _ double (.ofAdd 1) (.ofAdd u) = .ofAdd (2 * u) := by
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rfl

/-- The lines labelled by rational numbers, all in degree `1`, on which the group of integers acts:
its generator doubles the labels. -/
def movedLines : BraidedGCrossed ℚ (Multiplicative ℤ) (PointedSkel ℚ (Multiplicative ℚ)) :=
  PointedSkel.crossed 1 (zpowersHom _ double) (fun _ _ => 1) (by simp) (by simp [mul_comm])
    (by simp) (by simp) (by simp)

theorem movedLines_unitIso_inv_val (Y : PointedSkel ℚ (Multiplicative ℚ)) :
    (movedLines.action.unitIso.inv.app Y).1 = 1 := by
  have h := congrArg Subtype.val (movedLines.action.map_unitIso_hom_app Y)
  rw [NatTrans.comp_app, PointedSkel.comp_val, GroupAction.congrIso_hom_app,
    PointedSkel.eqToHom_val] at h
  have h₁ : (movedLines.action.unitIso.hom.app Y).1 = 1 := h.trans (mul_one _)
  have h := congrArg Subtype.val (movedLines.action.unitIso.inv_hom_id_app Y)
  rwa [PointedSkel.comp_val, h₁, mul_one] at h

section Colours

variable {X : Type v} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* Multiplicative ℤ) {P : GGraph X x}
  (hd : ∀ {p : P.Point} {r} (γ : P.Track p (.inl r)), GGraph.degree φ γ = 1)
  (τ : ∀ r, (p : P.Point) × P.Track p (.inl r)) (u : ℚ)

/-- The label of the track `γ` if the chosen track `τ r` of the arc has the label `u`. -/
def label {p : P.Point} {r} (γ : P.Track p (.inl r)) : Multiplicative ℚ :=
  zpowersHom _ double (GGraph.elem φ (p := p) (q := (τ r).1) (γ.trans (τ r).2.symm)) (.ofAdd u)

theorem label_trans {p q : P.Point} {r} (β : P.Detour p q) (γ : P.Track q (.inl r)) :
    label φ τ u (p := p) (β.trans γ) = zpowersHom _ double (GGraph.elem φ β) (label φ τ u γ) := by
  have h := elem_trans φ β (r := (τ r).1) (γ.trans (τ r).2.symm)
  rw [label, Path.Homotopic.Quotient.trans_assoc, h, map_mul]
  rfl

theorem label_self (r) : label φ τ u (τ r).2 = .ofAdd u := by
  rw [label, Path.Homotopic.Quotient.trans_symm, elem_refl, map_one]
  rfl

/-- If the track that first runs once around has the label `v`, then twice the label of the track is
`v`. -/
theorem label_eq_iff {β : ∀ r, P.Detour (τ r).1 (τ r).1} (r)
    (hβ : GGraph.elem φ (β r) = .ofAdd 1) (v : ℚ) :
    label φ (fun r => ⟨(τ r).1, (β r).trans (τ r).2⟩) v (τ r).2 = .ofAdd u ↔ v = 2 * u := by
  have h := label_trans φ (fun r => ⟨(τ r).1, (β r).trans (τ r).2⟩) v (β r) (τ r).2
  rw [label_self φ (fun r => ⟨(τ r).1, (β r).trans (τ r).2⟩), hβ] at h
  refine ⟨fun h' => ?_, fun h' => (zpowersHom _ double (.ofAdd 1)).injective ?_⟩
  · rw [h', double_ofAdd] at h
    exact h
  · rw [← h, double_ofAdd, h']

variable [IsEmpty (Fin P.graph.coupons)]

/-- The colouring with the lines of given labels for all tracks. -/
def ofLabels (l : ∀ {p : P.Point} {r}, P.Track p (.inl r) → Multiplicative ℚ)
    (hl : ∀ {p q : P.Point} {r} (β : P.Detour p q) (γ : P.Track q (.inl r)),
      l (p := p) (β.trans γ) = zpowersHom _ double (GGraph.elem φ β) (l γ)) :
    Colouring movedLines φ P where
  colour γ := ⟨l γ⟩
  colour_mem γ := (hd γ).symm
  iso β γ γ' hγ a ha := PointedSkel.scalarIso (by subst hγ ha; exact hl β γ) 1
  iso_refl _ _ _ := by
    ext
    exact PointedSkel.hom_ext (movedLines_unitIso_inv_val _).symm
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)
  hom {_ c} := isEmptyElim c
  hom_natural {_ _ c} := isEmptyElim c

/-- The graph `P` without coupons, whose arcs have the degree `1`, coloured by the line labelled `u`
along the chosen tracks `τ`. -/
def alongTracks : ColouredXGraph movedLines φ where
  toXGraph := P
  colouring := ofLabels φ hd (label φ τ u) (label_trans φ τ u)

/-- Two such colourings are equal if a chosen track has the same label in both. -/
theorem alongTracks_congr {τ τ' : ∀ r, (p : P.Point) × P.Track p (.inl r)} {u v : ℚ}
    (h : ∀ r, label φ τ' v (τ r).2 = .ofAdd u) :
    (alongTracks φ hd τ u).colouring = (alongTracks φ hd τ' v).colouring := by
  have h : @label _ _ _ φ P τ u = @label _ _ _ φ P τ' v := by
    funext p r γ
    have h₁ := label_trans φ τ' v (p := p) (γ.trans (τ r).2.symm) (τ r).2
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, h] at h₁
    exact h₁.symm
  have key : ∀ {l l' : ∀ {p : P.Point} {r}, P.Track p (.inl r) → Multiplicative ℚ} (_ : @l = @l')
      (hl hl'), ofLabels φ hd l hl = ofLabels φ hd l' hl' := by
    rintro l _ rfl _ _
    rfl
  exact key h (label_trans φ τ u) (label_trans φ τ' v)

end Colours

/-- The fundamental group of the circle. -/
def circleEquiv : FundamentalGroup.Concat UnitAddCircle 0 ≃* Multiplicative ℤ :=
  (MulEquiv.op (AddCircle.fundamentalGroupEquiv 1 _)).trans MulOpposite.opMulEquiv.symm

/-- The torus. -/
abbrev torus : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2 := torusX PUnit.unit

/-- The first coordinate of the torus. -/
def winding : C(torus.M, UnitAddCircle) :=
  ⟨fun m : Manifold.FlatTorus 2 => m 0, continuous_apply (A := fun _ : Fin 2 => UnitAddCircle) 0⟩

/-- The point of the torus with the first coordinate `y` and the second coordinate `0`. -/
def around : C(UnitAddCircle, torus.M) :=
  ⟨fun y => Pi.single (M := fun _ : Fin 2 => UnitAddCircle) 0 y,
    continuous_single (A := fun _ : Fin 2 => UnitAddCircle) 0⟩

theorem winding_around (y : UnitAddCircle) : winding (around y) = y :=
  Pi.single_eq_same (M := fun _ : Fin 2 => UnitAddCircle) 0 y

variable {i : ℝ × ℝ → torus.M}
  (hi : IsThick torus.cylinderCobordism.toCobordism univ (upright torus i))
  (ha : i (1 / 2, 0) ∉ torus.basepoints)

/-- The cylinder over the torus with an arc, and with the first coordinate as its map. -/
def wound : GGraph UnitAddCircle 0 :=
  overMap (markedStrand hi ha) ⟨winding.comp ⟨fun w => (pair (M := torus) w.1).2, by fun_prop⟩, by
    have h : ∀ m : Manifold.FlatTorus 2, m = 0 → m 0 = 0 := fun m hm => congrFun hm 0
    rintro ⟨w, hw⟩ ((⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h')
    exacts [h m hm, h m hm, h'.elim]⟩

/-- A base point of the cylinder lies over that of the torus. -/
theorem exists_slice_eq (p : (wound hi ha).Point) :
    ∃ t, (p.1.1 : torus.cylinderCobordism.W) = torus.slice t (around 0) := by
  have h₀ : around 0 = (0 : Manifold.FlatTorus 2) := Pi.single_zero _
  obtain (⟨m, hm, h⟩ | ⟨m, hm, h⟩) | h := p.2
  · exact ⟨⊥, h.symm.trans (congrArg (torus.slice ⊥) ((show m = _ from hm).trans h₀.symm))⟩
  · exact ⟨⊤, h.symm.trans (congrArg (torus.slice ⊤) ((show m = _ from hm).trans h₀.symm))⟩
  · exact h.elim

/-- The loop in the cylinder that runs once around the circle. -/
theorem exists_detour (h : ∀ y, i (1 / 2, 0) ≠ around y) (p : (wound hi ha).Point) :
    ∃ β : (wound hi ha).Detour p p, GGraph.elem circleEquiv β = .ofAdd 1 := by
  obtain ⟨t, ht⟩ := exists_slice_eq hi ha p
  have hm : ∀ y, (torus.slice t (around y) : torus.cylinderCobordism.W) ∈
      (wound hi ha).graph.supportᶜ := fun y hy =>
    h y ((mem_support_markedStrand hi ha).1 hy).symm
  let l : Path (0 : UnitAddCircle) 0 := AddCircle.loop 1 0 1
  have hp : ∀ y, y = (0 : UnitAddCircle) → (⟨torus.slice t (around y), hm y⟩ :
      ↥(wound hi ha).graph.supportᶜ) = p.1 := by
    rintro _ rfl
    exact Subtype.ext ht.symm
  let β : Path p.1 p.1 :=
    { toFun := fun s => ⟨torus.slice t (around (l s)), hm _⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_slice_uncurry.comp (continuous_const.prodMk (by fun_prop))
      source' := hp _ l.source
      target' := hp _ l.target }
  refine ⟨.mk β, ?_⟩
  rw [elem_eq_map circleEquiv ⟨_, rfl⟩]
  refine Eq.trans ?_ (AddCircle.fundamentalGroupEquiv_loop 1 0 1)
  exact congrArg (fun γ => AddCircle.fundamentalGroupEquiv 1 _ (FundamentalGroup.fromPath (.mk γ)))
    (Path.ext (funext fun s => winding_around (l s)))

/-- There is a graph over the circle with one arc, of degree `1`, and no coupons that has loops at
its base points which run once around the circle. -/
theorem exists_winding : ∃ P : GGraph UnitAddCircle 0, IsEmpty (Fin P.graph.coupons) ∧
    (∃ r : Fin P.graph.arcs, ∀ r', r' = r) ∧
      (∀ {p : P.Point} {r} (γ : P.Track p (.inl r)), GGraph.degree circleEquiv γ = 1) ∧
        ∀ p : P.Point, ∃ β : P.Detour p p, GGraph.elem circleEquiv β = .ofAdd 1 := by
  let V : Set (Manifold.FlatTorus 2) := {m | m 1 ≠ 0}
  have hV : IsOpen V :=
    isOpen_ne.preimage (continuous_apply (A := fun _ : Fin 2 => UnitAddCircle) 1)
  let a : Manifold.FlatTorus 2 := fun _ => ((1 / 2 : ℝ) : UnitAddCircle)
  have ha : a ∈ V := fun h => by
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    have h₂ : (2 * n : ℤ) = 1 := by
      have := congrArg (2 * ·) hn
      simp at this
      exact_mod_cast this
    omega
  obtain ⟨i, -, -, -, hi, hT⟩ := exists_straight_column torus a (hV.mem_nhds ha)
  have h₀ : i (1 / 2, 0) ∉ torus.basepoints := fun h =>
    hi (1 / 2, 0) (congrFun (show @Eq (Manifold.FlatTorus 2) (i (1 / 2, 0)) 0 from h) 1)
  have h₁ : ∀ y, i (1 / 2, 0) ≠ around y := fun y h =>
    hi (1 / 2, 0) ((congrArg (fun m : Manifold.FlatTorus 2 => m 1) h).trans
      (Pi.single_eq_of_ne (M := fun _ : Fin 2 => UnitAddCircle) one_ne_zero y))
  exact ⟨wound hT h₀, inferInstanceAs (IsEmpty (Fin 0)), ⟨(0 : Fin 1), fun r => Subsingleton.elim
    (α := Fin 1) r 0⟩,
    fun γ => GGraph.degree_eq_one circleEquiv ⟨_, rfl⟩ (cylMap winding) (fun _ => rfl) γ,
    exists_detour hT h₀ h₁⟩

end Supplements.GraphHQFT
