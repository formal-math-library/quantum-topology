/-
Surfaces of flags that are discs.
-/
import Canon.Lemmas.Links5.Proofs.FlagCircle
import Canon.Lemmas.Links5.Proofs.FlagSphere
import Canon.Lemmas.Links5.Proofs.PlaneDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.Surface.PolygonSurface.Sphere

/-!
# Discs made of flags

Two copies of a connected surface with border of Euler characteristic one, glued along the border,
are a sphere, so the surface lies in the plane. Its border is one closed curve, so the surface is a
disc.

## Main definitions

* `Links5.border`: the border of a surface of flags.
* `Links5.toDouble`, `Links5.foldDouble`: the surface and its double.
* `Links5.borderChanges`, `Links5.borderCurve`: the border as a curve.

## Main results

* `Links5.exists_isClosedEmbedding_plane`: discs lie in the plane.
* `Links5.exists_homeomorph_closedBall`: they are round discs, with the border as the circle.
-/

open Set Metric Topology
open FlagSurface NormalSurfaces.Knottedness StateCircles

namespace Links5

/-- The border of a surface of flags: the points of the sides that belong to one polygon only. -/
def border {Φ : Type*} (s : Fin 3 → Equiv.Perm Φ) : Set (FlagSpace s) :=
  {p | ∃ x z, s 2 x = x ∧ z.1 2 = 0 ∧ FlagSpace.point s x z = p}

variable {Φ : Type} {r₀ r₁ r₂ : Equiv.Perm Φ}

/-- A copy of a surface with border in the double. -/
def toDouble [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) (c : Bool) :
    FlagSpace ![r₀, r₁, r₂] →
      FlagSpace ![doublePerm r₀, doublePerm r₁, doubleSwap r₂ h.invol₂] :=
  FlagSpace.lift (F := fun x z => .point _ (x, c) z) fun i x z hz => by
    fin_cases i
    · exact FlagSpace.point_step (i := 0) hz (x, c)
    · exact FlagSpace.point_step (i := 1) hz (x, c)
    · by_cases hx : r₂ x = x
      · exact congrArg (fun y => FlagSpace.point _ (y, c) z) hx
      · refine Eq.trans ?_ (FlagSpace.point_step (i := 2) hz (x, c))
        exact congrArg (fun y => FlagSpace.point _ y z) ((if_neg hx).symm)

/-- Changes of cells in the double are changes in the surface. -/
theorem fst_double [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) (i : Fin 3) (x : Φ × Bool) :
    (![doublePerm r₀, doublePerm r₁, doubleSwap r₂ h.invol₂] i x).1 = ![r₀, r₁, r₂] i x.1 := by
  fin_cases i
  · rfl
  · rfl
  · show (doubleSwap r₂ h.invol₂ x).1 = r₂ x.1
    rw [doubleSwap_apply]
    split_ifs with hx
    exacts [hx.symm, rfl]

/-- The double folded onto the surface. -/
def foldDouble [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    FlagSpace ![doublePerm r₀, doublePerm r₁, doubleSwap r₂ h.invol₂] →
      FlagSpace ![r₀, r₁, r₂] :=
  FlagSpace.map Prod.fst (fst_double h)

theorem foldDouble_toDouble [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) (c : Bool)
    (p : FlagSpace ![r₀, r₁, r₂]) : foldDouble h (toDouble h c p) = p := by
  obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
  rfl

theorem continuous_toDouble [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂) (c : Bool) :
    Continuous (toDouble h c) :=
  FlagSpace.continuous_iff.2 fun x => FlagSpace.continuous_point (x, c)

/-- The two copies meet in the border. -/
theorem toDouble_eq_toDouble_iff [DecidableEq Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (p q : FlagSpace ![r₀, r₁, r₂]) :
    toDouble h false p = toDouble h true q ↔ p = q ∧ p ∈ border ![r₀, r₁, r₂] := by
  constructor
  · intro e
    have hpq : p = q := by
      rw [← foldDouble_toDouble h false p, e, foldDouble_toDouble]
    subst hpq
    obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
    refine ⟨rfl, ?_⟩
    have hfst : ∀ {u v},
        SharesCells ![doublePerm r₀, doublePerm r₁, doubleSwap r₂ h.invol₂] z.1 u v →
          SharesCells ![r₀, r₁, r₂] z.1 u.1 v.1 := fun e => e.map (f := Prod.fst) (fst_double h)
    have key : ∀ u v, SharesCells ![doublePerm r₀, doublePerm r₁, doubleSwap r₂ h.invol₂] z.1 u v →
        u.2 = v.2 ∨ ∃ w, r₂ w = w ∧ z.1 2 = 0 ∧ SharesCells ![r₀, r₁, r₂] z.1 w u.1 := by
      intro u v e
      induction e with
      | rel u v e =>
        obtain ⟨i, hi, rfl⟩ := e
        fin_cases i
        · exact .inl rfl
        · exact .inl rfl
        · by_cases hu : r₂ u.1 = u.1
          · exact .inr ⟨u.1, hu, hi, .refl _⟩
          · exact .inl (congrArg Prod.snd (if_neg hu : doubleSwap r₂ h.invol₂ u = _)).symm
      | refl u => exact .inl rfl
      | symm u v e ih =>
        exact ih.imp Eq.symm fun ⟨w, hw, hz, hwu⟩ => ⟨w, hw, hz, hwu.trans (hfst e)⟩
      | trans u v w e e' ih ih' =>
        rcases ih with ih | ih
        · exact ih'.imp ih.trans fun ⟨w, hw, hz, hwv⟩ => ⟨w, hw, hz, hwv.trans (hfst e).symm⟩
        · exact .inr ih
    obtain ⟨w, hw, hz, hwx⟩ := (key _ _ (FlagSpace.point_eq_point_iff.1 e).2).resolve_left
      Bool.false_ne_true
    exact ⟨w, z, hw, hz, FlagSpace.point_eq_point_iff.2 ⟨rfl, hwx⟩⟩
  · rintro ⟨rfl, w, z, hw, hz, rfl⟩
    refine (FlagSpace.point_step (i := 2) hz (w, false)).symm.trans ?_
    exact congrArg (fun y => FlagSpace.point _ y z) (if_pos hw)

/-- **A disc lies in the plane**, with its inside open. -/
theorem exists_isClosedEmbedding_plane [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1) {x₀ : Φ} (hx₀ : r₂ x₀ = x₀) :
    ∃ f : FlagSpace ![r₀, r₁, r₂] → ℂ, IsClosedEmbedding f ∧
      IsOpen (f '' (border ![r₀, r₁, r₂])ᶜ) := by
  classical
  have : Nonempty Φ := ⟨x₀⟩
  obtain ⟨e⟩ := nonempty_homeomorph_sphere h.isFlagSurface_double (h.isConnected_double hc hx₀)
    (by rw [h.eulerChar_double, hχ, mul_one])
  have hinj : ∀ c, Function.Injective (toDouble h c) := fun c p q e => by
    rw [← foldDouble_toDouble h c p, e, foldDouble_toDouble]
  let p₀ := toDouble h true (.point _ x₀ (stdSimplex.vertex 2))
  have hp₀ : ∀ p, toDouble h false p ∈ ({p₀}ᶜ : Set _) := fun p e => by
    obtain ⟨rfl, x, z, -, hz, e⟩ := (toDouble_eq_toDouble_iff h _ _).1 e
    obtain ⟨rfl, -⟩ := FlagSpace.point_eq_point_iff.1 e
    simp at hz
  obtain ⟨ψ⟩ := Surface.exists_homeomorph_compl_singleton e p₀
  refine ⟨fun p => ψ ⟨toDouble h false p, hp₀ p⟩, ?_, ?_⟩
  · refine Continuous.isClosedEmbedding (ψ.continuous.comp
      ((continuous_toDouble h false).subtype_mk hp₀)) fun p q e => ?_
    exact hinj false (congrArg Subtype.val (ψ.injective e))
  · have ho : IsOpen (range (toDouble h true))ᶜ :=
      (isCompact_range (continuous_toDouble h true)).isClosed.isOpen_compl
    convert ψ.isOpenMap _ (ho.preimage continuous_subtype_val) using 1
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ?_, rfl⟩
      rintro ⟨q, hq⟩
      exact hp ((toDouble_eq_toDouble_iff h _ _).1 hq.symm).2
    · rintro ⟨⟨p, hp⟩, hp', rfl⟩
      obtain ⟨⟨x, c⟩, z, rfl⟩ := FlagSpace.exists_point p
      cases c
      · refine ⟨.point _ x z, fun hb => hp' ?_, rfl⟩
        exact ⟨_, ((toDouble_eq_toDouble_iff h _ _).2 ⟨rfl, hb⟩).symm⟩
      · exact absurd ⟨.point _ x z, rfl⟩ hp'

/-! ### The border -/

/-- The other flag of the border at the same corner. -/
noncomputable def otherSide [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    Equiv.Perm {x // r₂ x = x} :=
  let f : {x // r₂ x = x} → {x // r₂ x = x} := fun x =>
    ⟨(existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ x.2).choose,
      (existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ x.2).choose_spec.1.2.1⟩
  have hf : Function.Involutive f := fun x => by
    obtain ⟨hne, hy, e⟩ :=
      (existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ x.2).choose_spec.1
    exact Subtype.ext ((existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ (f x).2).unique
      (existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ (f x).2).choose_spec.1
        ⟨hne.symm, x.2, Setoid.symm' _ e⟩)
  hf.toPerm f

/-- The other flag of the border at a corner is the one that is joined to a given one there. -/
theorem eq_otherSide_iff [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) {x y : {x // r₂ x = x}} :
    y = otherSide h x ↔ y ≠ x ∧ circleSetoid r₁ r₂ x y := by
  have hu := existsUnique_other_fixed h.invol₁ h.ne₁ h.invol₂ x.2
  constructor
  · rintro rfl
    exact ⟨fun e => hu.choose_spec.1.1 (congrArg Subtype.val e), hu.choose_spec.1.2.2⟩
  · rintro ⟨hne, e⟩
    exact Subtype.ext (hu.unique ⟨fun e => hne (Subtype.ext e), y.2, e⟩ hu.choose_spec.1)

/-- The flags of the border with the changes of the corner and of the side. -/
noncomputable def borderChanges [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    Fin 2 → Equiv.Perm {x // r₂ x = x} :=
  ![r₀.subtypePerm fun x => ⟨fun hx => h.invol₀ x ▸ h.fixed_apply₀ hx, h.fixed_apply₀⟩,
    otherSide h]

/-- The border of a disc is one closed curve. -/
theorem circleSetoid_borderChanges [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1) (x y) :
    circleSetoid (borderChanges h 0) (borderChanges h 1) x y := by
  have key : ∀ u v, boundarySetoid r₀ r₁ r₂ u v → (r₂ u = u ↔ r₂ v = v) ∧
      ∀ hu hv, circleSetoid (borderChanges h 0) (borderChanges h 1) ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v e
    induction e with
    | rel u v e =>
      obtain ⟨hu, hv, e⟩ := e
      refine ⟨iff_of_true hu hv, fun _ _ => ?_⟩
      rcases e with rfl | e
      · exact circleSetoid_left (borderChanges h 0) (borderChanges h 1) ⟨u, hu⟩
      · by_cases huv : (⟨v, hv⟩ : {x // r₂ x = x}) = ⟨u, hu⟩
        · rw [huv]
        · rw [(eq_otherSide_iff h).2 ⟨huv, e⟩]
          exact circleSetoid_right (borderChanges h 0) (borderChanges h 1) ⟨u, hu⟩
    | refl u => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
    | symm u v _ ih => exact ⟨ih.1.symm, fun hu hv => Setoid.symm' _ (ih.2 hv hu)⟩
    | trans u v w _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hu hw =>
        Setoid.trans' _ (ih.2 hu (ih.1.1 hu)) (ih'.2 (ih.1.1 hu) hw)⟩
  exact (key _ _ (h.boundarySetoid_of_eulerChar_eq_one hc hχ x.2 y.2)).2 x.2 y.2

/-- The border of a disc is a circle. -/
theorem nonempty_circle_homeomorph_border [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1) {x₀ : Φ} (hx₀ : r₂ x₀ = x₀) :
    Nonempty (Circle ≃ₜ FlagSpace (borderChanges h)) := by
  have : Nonempty {x // r₂ x = x} := ⟨⟨x₀, hx₀⟩⟩
  exact nonempty_circle_homeomorph (fun x => Subtype.ext (h.invol₀ x.1))
    (fun x e => h.ne₀ x.1 (congrArg Subtype.val e))
    (fun x => (Equiv.symm_apply_apply (otherSide h) x :))
    (fun x => ((eq_otherSide_iff h).1 rfl).1) (circleSetoid_borderChanges h hc hχ)

/-- The coordinates of a point of a side in the triangle of its flag. -/
def onSide (z : stdSimplex ℝ (Fin 2)) : stdSimplex ℝ (Fin 3) :=
  ⟨![z 0, z 1, 0], fun i => by
    fin_cases i
    exacts [z.2.1 0, z.2.1 1, le_rfl], by
    simpa [Fin.sum_univ_three] using stdSimplex.add_eq_one z⟩

/-- The border as a curve in the surface. -/
noncomputable def borderCurve [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    FlagSpace (borderChanges h) → FlagSpace ![r₀, r₁, r₂] :=
  FlagSpace.lift (F := fun x z => .point _ x.1 (onSide z)) fun i x z hz => by
    fin_cases i
    · exact FlagSpace.point_step (s := ![r₀, r₁, r₂]) (i := 0) (z := onSide z) hz x.1
    · refine FlagSpace.point_eq_point_iff.2 ⟨rfl, ?_⟩
      have h1 : z 1 = 0 := hz
      have h0 := stdSimplex.add_eq_one z
      have e : (onSide z).1 = (sidePoint 0 0).1 := by
        ext i
        rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
        fin_cases i <;> simp [onSide, h1]
        linarith
      rw [e, sharesCells_vertex_iff]
      exact Setoid.symm' _ ((eq_otherSide_iff h).1 rfl).2

/-- The border is run through continuously. -/
theorem continuous_borderCurve [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    Continuous (borderCurve h) := by
  have hc : ∀ i, Continuous fun z : stdSimplex ℝ (Fin 2) => z i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine FlagSpace.continuous_iff.2 fun x => (FlagSpace.continuous_point x.1).comp
    (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  fin_cases i
  exacts [hc 0, hc 1, continuous_const]

/-- The border is a simple curve. -/
theorem borderCurve_injective [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    Function.Injective (borderCurve h) := by
  intro p q e
  obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
  obtain ⟨y, w, rfl⟩ := FlagSpace.exists_point q
  obtain ⟨e, hxy⟩ := FlagSpace.point_eq_point_iff.1 e
  obtain rfl : z = w := by
    have h0 : z 0 = w 0 := congrFun (congrArg Subtype.val e) 0
    have h1 : z 1 = w 1 := congrFun (congrArg Subtype.val e) 1
    ext i
    fin_cases i
    exacts [h0, h1]
  refine FlagSpace.point_eq_point_iff.2 ⟨rfl, ?_⟩
  have hsum := stdSimplex.add_eq_one z
  by_cases h1 : z 1 = 0
  · have e : (onSide z).1 = (sidePoint 0 0).1 := by
      ext i
      rw [sidePoint_apply _ (left_mem_Icc.2 zero_le_one)]
      fin_cases i <;> simp [onSide, h1]
      linarith
    rw [e, sharesCells_vertex_iff] at hxy
    by_cases hne : y = x
    · exact hne ▸ .refl _
    · exact (eq_otherSide_iff h).2 ⟨hne, hxy⟩ ▸ .step (i := 1) h1 x
  · -- the flags at a point inside the side
    let f : Φ → Set Φ := fun x => {u | u = x ∨ u = r₂ x ∨ z 0 = 0 ∧ (u = r₀ x ∨ u = r₀ (r₂ x))}
    have e : f x.1 = f y.1 := hxy.apply_eq fun i hi x => by
      ext u
      fin_cases i
      · have hi : z 0 = 0 := hi
        show (u = r₀ x ∨ u = r₂ (r₀ x) ∨ z 0 = 0 ∧ (u = r₀ (r₀ x) ∨ u = r₀ (r₂ (r₀ x)))) ↔
          (u = x ∨ u = r₂ x ∨ z 0 = 0 ∧ (u = r₀ x ∨ u = r₀ (r₂ x)))
        rw [← h.comm, h.invol₀, h.invol₀]
        tauto
      · exact absurd hi h1
      · show (u = r₂ x ∨ u = r₂ (r₂ x) ∨ z 0 = 0 ∧ (u = r₀ (r₂ x) ∨ u = r₀ (r₂ (r₂ x)))) ↔
          (u = x ∨ u = r₂ x ∨ z 0 = 0 ∧ (u = r₀ x ∨ u = r₀ (r₂ x)))
        rw [h.invol₂]
        tauto
    have hy : y.1 ∈ f x.1 := e ▸ .inl rfl
    simp only [f, mem_ofPred_eq, x.2, or_self] at hy
    rcases hy with hy | hy | ⟨h0, hy⟩
    · exact Subtype.ext hy ▸ .refl _
    · exact Subtype.ext hy ▸ .refl _
    · have : y = borderChanges h 0 x := Subtype.ext hy
      exact this ▸ .step h0 x

/-- The border is where the curve runs. -/
theorem range_borderCurve [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    range (borderCurve h) = border ![r₀, r₁, r₂] := by
  ext p
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x, z, rfl⟩ := FlagSpace.exists_point p
    exact ⟨x.1, onSide z, x.2, rfl, rfl⟩
  · rintro ⟨x, z, hx, hz, rfl⟩
    have hsum := z.2.2
    rw [Fin.sum_univ_three, hz, add_zero] at hsum
    refine ⟨.point _ ⟨x, hx⟩ ⟨![z 0, z 1], fun i => ?_, (Fin.sum_univ_two _).trans hsum⟩, ?_⟩
    · fin_cases i
      exacts [z.2.1 0, z.2.1 1]
    · refine congrArg (FlagSpace.point _ x) (Subtype.ext (funext fun i => ?_))
      fin_cases i
      exacts [rfl, rfl, hz.symm]

/-- **A connected surface with border of Euler characteristic one is a disc** whose circle is the
border. -/
theorem exists_homeomorph_closedBall [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hc : IsConnected r₀ r₁ r₂) (hχ : eulerChar r₀ r₁ r₂ = 1) {x₀ : Φ} (hx₀ : r₂ x₀ = x₀) :
    ∃ e : FlagSpace ![r₀, r₁, r₂] ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p, ‖(e p : ℂ)‖ = 1 ↔ p ∈ border ![r₀, r₁, r₂] := by
  obtain ⟨f, hf, hfo⟩ := exists_isClosedEmbedding_plane h hc hχ hx₀
  obtain ⟨t⟩ := nonempty_circle_homeomorph_border h hc hχ hx₀
  have hr : range (f ∘ borderCurve h ∘ t) = f '' border ![r₀, r₁, r₂] := by
    rw [range_comp, t.surjective.range_comp, range_borderCurve]
  have hun : f '' (border ![r₀, r₁, r₂])ᶜ ∪ f '' border ![r₀, r₁, r₂] = range f := by
    rw [← image_union, compl_union_self, image_univ]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_homeomorph_image_eq_ball
    (hf.continuous.comp ((continuous_borderCurve h).comp t.continuous))
    (hf.injective.comp ((borderCurve_injective h).comp t.injective)) hfo
    ⟨_, .point _ x₀ (stdSimplex.vertex 2), fun ⟨x, z, _, hz, e⟩ => by
      obtain ⟨rfl, -⟩ := FlagSpace.point_eq_point_iff.1 e
      simp at hz, rfl⟩
    ((isCompact_range hf.continuous).isBounded.subset (image_subset_range _ _))
    (by
      rw [hr, hun]
      exact hf.isClosed_range.closure_subset_iff.2 (image_subset_range _ _))
    (by
      rw [hr]
      exact (disjoint_image_iff hf.injective).2 disjoint_compl_left)
  rw [hr] at hΨ'
  have hF := Ψ.isClosedEmbedding.comp hf
  have hFr : range (Ψ ∘ f) = closedBall 0 1 := by
    rw [range_comp, ← hun, image_union, hΨ, hΨ', ball_union_sphere]
  refine ⟨hF.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hFr), fun p => ?_⟩
  show ‖Ψ (f p)‖ = 1 ↔ _
  rw [← mem_sphere_zero_iff_norm, ← hΨ', Ψ.injective.mem_set_image, hf.injective.mem_set_image]

end Links5
