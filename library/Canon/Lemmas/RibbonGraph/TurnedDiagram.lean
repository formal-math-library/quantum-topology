/-
Diagrams of ribbon graphs turned upside down.
-/
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# Diagrams turned upside down

A diagram of a ribbon graph in the cube is turned over by the reflection of the height.  Its ribbons
run against those of the diagram, with the same colours and framings, and each coupon has its two
bases exchanged and is coloured by a given morphism the other way.

## Main definitions

* `BordismPresentation.ModularFunctor.turnedDiagram D g`: the diagram `D` turned over, its coupons
  coloured by `g`.

## Main results

* `BordismPresentation.ModularFunctor.figure_turnedDiagram`: the figure of a turned diagram.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory DGGPR MonoidalCategory RibbonGraphB Set Filter Function

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The reflection of the height, which turns the cube upside down. -/
def flipHeight (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 1 - p.2.2)

/-- Turning the cube twice gives the cube. -/
theorem flipHeight_flipHeight (p : ℝ × ℝ × ℝ) : flipHeight (flipHeight p) = p := by
  simp [flipHeight]

/-- Turning the cube is smooth. -/
theorem contDiff_flipHeight : ContDiff ℝ ∞ flipHeight :=
  contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_const.sub (contDiff_snd.comp contDiff_snd)))

/-- Turning the cube keeps the open cube. -/
theorem flipHeight_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    flipHeight p ∈ openCube := by
  obtain ⟨h1, h2, h3⟩ := hp
  exact ⟨h1, (sub_pos.2 h3 : 0 < 1 - p.2.2), (sub_lt_self 1 h2 : 1 - p.2.2 < 1)⟩

/-- The differential of the reflection of the height. -/
def turnVec : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem turnVec_apply (v : ℝ × ℝ × ℝ) : turnVec v = (v.1, v.2.1, -v.2.2) :=
  rfl

theorem turnVec_turnVec (v : ℝ × ℝ × ℝ) : turnVec (turnVec v) = v := by
  simp [turnVec_apply]

theorem hasFDerivAt_flipHeight (p : ℝ × ℝ × ℝ) : HasFDerivAt flipHeight turnVec p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
    ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_sub 1))

theorem flipHeight_level (x y : ℝ) (top : Bool) :
    flipHeight (x, y, level top) = (x, y, level (!top)) := by
  cases top <;> simp [flipHeight, level]

/-- The square with its two bases exchanged. -/
def flipSquare (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, 1 - q.2)

theorem hasFDerivAt_flipSquare (q : ℝ × ℝ) :
    HasFDerivAt flipSquare ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub 1)

theorem flipSquare_mem {q : ℝ × ℝ} (h : q ∈ unitSquare) : flipSquare q ∈ unitSquare :=
  ⟨h.1, by simp only [flipSquare]; constructor <;> linarith [h.2.1, h.2.2]⟩

theorem flipSquare_level (x : ℝ) (top : Bool) : flipSquare (x, level top) = (x, level (!top)) := by
  cases top <;> simp [flipSquare, level]

/-- The unit square with its two bases exchanged. -/
def turnSquare : unitSquare ≃ₜ unitSquare where
  toFun q := ⟨flipSquare q, flipSquare_mem q.2⟩
  invFun q := ⟨flipSquare q, flipSquare_mem q.2⟩
  left_inv q := Subtype.ext (by simp [flipSquare])
  right_inv q := Subtype.ext (by simp [flipSquare])
  continuous_toFun := by unfold flipSquare; fun_prop
  continuous_invFun := by unfold flipSquare; fun_prop

theorem turnSquare_turnSquare (q : unitSquare) : turnSquare (turnSquare q) = q :=
  turnSquare.left_inv q

/-- Exchanging the bases keeps squares the same coupon. -/
theorem isSameCoupon_comp_turnSquare {X : Type*} {w w' : unitSquare → X} (h : IsSameCoupon w w') :
    IsSameCoupon (w ∘ turnSquare) (w' ∘ turnSquare) := by
  obtain ⟨ρ, hρ, hb, hm⟩ := h
  have h0 : ∀ q : unitSquare, ((turnSquare q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 1) ∧
      ((turnSquare q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 0) := fun q => by
    show (1 - (q : ℝ × ℝ).2 = 0 ↔ _) ∧ (1 - (q : ℝ × ℝ).2 = 1 ↔ _)
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩⟩
  refine ⟨(turnSquare.trans ρ).trans turnSquare, fun q => ?_, fun q => ⟨?_, ?_⟩,
    fun q q' hqq hq hle => ?_⟩
  · show w' (turnSquare q) = w (turnSquare (turnSquare (ρ (turnSquare q))))
    rw [turnSquare_turnSquare, hρ]
  · exact (h0 _).1.trans ((hb _).2.trans (h0 q).2)
  · exact (h0 _).2.trans ((hb _).1.trans (h0 q).1)
  · exact hm _ _ (show 1 - (q : ℝ × ℝ).2 = 1 - (q' : ℝ × ℝ).2 by rw [hqq])
      (hq.symm.imp (h0 q).1.2 (h0 q).2.2) hle

/-- The ribbon graph with all directions reversed and the bases of the coupons exchanged. -/
abbrev turnedGraph (Γ : RibbonGraphB) : RibbonGraphB where
  ribbons := Γ.ribbons
  coupons := Γ.coupons
  dir r := !Γ.dir r
  annular := Γ.annular
  legs c top := Γ.legs c (!top)
  legs_nodup c top := Γ.legs_nodup c _
  legs_disjoint c top c' top' h := Γ.legs_disjoint c _ c' _ fun e => h (by
    simp only [Prod.mk.injEq] at e
    rw [e.1, Bool.not_inj e.2])
  annular_not_leg r e c top h := Γ.annular_not_leg r e c _ h

theorem upward_turnedGraph (Γ : RibbonGraphB) (b : Fin Γ.ribbons × Bool) (below : Bool) :
    (turnedGraph Γ).upward b below = Γ.upward b (!below) := by
  show ((b.2 == !Γ.dir b.1) == below) = ((b.2 == Γ.dir b.1) == !below)
  cases b.2 <;> cases Γ.dir b.1 <;> cases below <;> rfl

/-- A free base stays free. -/
theorem isFree_of_turnedGraph {Γ : RibbonGraphB} {b : Fin Γ.ribbons × Bool}
    (h : (turnedGraph Γ).IsFree b) : Γ.IsFree b :=
  ⟨h.1, fun c top hm => h.2 c (!top) (show b ∈ Γ.legs c (!(!top)) by rwa [Bool.not_not])⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A base of a turned coupon carries the object of the other base. -/
theorem baseColour_turnedGraph (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) : (turnedGraph Γ).baseColour col c top = Γ.baseColour col c (!top) := by
  refine congrArg tensorList (List.map_congr_left fun b _ => ?_)
  simp only [legColour, upward_turnedGraph]

variable {A B : Boundary C}

/-- The diagram turned over, its coupons coloured by `g`. -/
def turnedDiagram (D : Diagram A B)
    (g : ∀ c, D.graph.baseColour D.colouring.ribbon c true ⟶
      D.graph.baseColour D.colouring.ribbon c false) : Diagram B A where
  graph := turnedGraph D.graph
  colouring :=
    { ribbon := D.colouring.ribbon
      coupon := fun c => eqToHom (baseColour_turnedGraph D.graph _ c false) ≫ g c ≫
        eqToHom (baseColour_turnedGraph D.graph _ c true).symm }
  strand r := flipHeight ∘ D.strand r
  framing r := turnVec ∘ D.framing r
  plaque c := flipHeight ∘ D.plaque c ∘ flipSquare
  boundary_covered top x hx := by
    obtain ⟨b, hb, he⟩ := D.boundary_covered (!top) x (by cases top <;> exact hx)
    refine ⟨b, ⟨hb.1, fun c top' => hb.2 c (!top')⟩, ?_⟩
    rw [comp_apply, he, flipHeight_level, Bool.not_not]
  plaque_upward c q hq := by
    have h := D.plaque_upward c (flipSquare q) (flipSquare_mem hq)
    rw [(((hasFDerivAt_flipHeight _).comp q ((((D.plaque_contDiff c).differentiable
      (by simp)) _).hasFDerivAt.comp q (hasFDerivAt_flipSquare q)))).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', turnVec_apply]
    rw [show ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) by simp, map_neg]
    simpa using h
  strand_contDiff r := contDiff_flipHeight.comp (D.strand_contDiff r)
  framing_contDiff r := turnVec.contDiff.comp (D.framing_contDiff r)
  plaque_contDiff c := contDiff_flipHeight.comp ((D.plaque_contDiff c).comp
    (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)))
  framing_independent r s hs := by
    have hinj : Injective turnVec := LeftInverse.injective turnVec_turnVec
    have h := (D.framing_independent r s hs).map' turnVec.toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    rw [((hasFDerivAt_flipHeight _).comp_hasDerivAt s
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv]
    refine (Eq.subst (motive := fun v => LinearIndependent ℝ v) ?_ h)
    funext i
    fin_cases i <;> rfl
  plaque_immersion c q hq := by
    rw [(((hasFDerivAt_flipHeight _).comp q ((((D.plaque_contDiff c).differentiable
      (by simp)) _).hasFDerivAt.comp q (hasFDerivAt_flipSquare q)))).fderiv]
    refine (LeftInverse.injective turnVec_turnVec).comp
      ((D.plaque_immersion c _ (flipSquare_mem hq)).comp fun x y e => ?_)
    simpa [Prod.ext_iff] using e
  annular_periodic r hr :=
    ⟨(D.annular_periodic r hr).1.comp _, (D.annular_periodic r hr).2.comp _⟩
  strand_injective r r' s s' hs hs' h :=
    D.strand_injective r r' s s' hs hs' ((LeftInverse.injective flipHeight_flipHeight) h)
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨e, e'⟩ := D.plaque_injective c c' _ _ (flipSquare_mem hq) (flipSquare_mem hq')
      ((LeftInverse.injective flipHeight_flipHeight) h)
    exact ⟨e, by simpa [flipSquare, Prod.ext_iff] using e'⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hmem, h1, h2⟩ := D.strand_plaque r c s (flipSquare q) hs (flipSquare_mem hq)
      ((LeftInverse.injective flipHeight_flipHeight) h)
    refine ⟨e, !top, by simpa using hmem, h1, ?_⟩
    simp only [flipSquare] at h2
    cases top <;> simp [level] at h2 ⊢ <;> linarith
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c (!top)
    refine ⟨xs, h1, h2, h3.imp fun {b x} hb => ?_⟩
    obtain ⟨he, ⟨α, β, hβ, hd⟩, hdet⟩ := hb
    have hκ : ∀ v : ℝ × ℝ, fderiv ℝ (flipHeight ∘ D.plaque c ∘ flipSquare) (x, level top) v =
        turnVec (fderiv ℝ (D.plaque c) (x, level (!top)) (v.1, -v.2)) := fun v => by
      rw [(((hasFDerivAt_flipHeight _).comp _ ((((D.plaque_contDiff c).differentiable
        (by simp)) _).hasFDerivAt.comp _ (hasFDerivAt_flipSquare (x, level top))))).fderiv,
        ← flipSquare_level]
      rfl
    have hv : ((0 : ℝ), -(1 : ℝ)) = -((0 : ℝ), (1 : ℝ)) := by simp
    refine ⟨?_, ⟨α, β, hβ, ?_⟩, ?_⟩
    · show flipHeight (D.strand b.1 (level b.2)) = flipHeight (D.plaque c (flipSquare _))
      rw [flipSquare_level, he]
    · rw [((hasFDerivAt_flipHeight _).comp_hasDerivAt _
        ((D.strand_contDiff b.1).differentiable (by simp) (level b.2)).hasDerivAt).deriv, hκ, hκ,
        ← map_smul, hd, map_add, map_smul, map_smul, neg_zero]
      simp only [hv, map_neg, smul_neg]
      have : outward (!top) = -outward top := by cases top <;> simp [outward]
      rw [this]
      module
    · rw [hκ, hκ, neg_zero]
      simp only [hv, map_neg, comp_apply, turnVec_apply]
      refine lt_of_lt_of_eq hdet ?_
      simp only [det3, Prod.fst_neg, Prod.snd_neg]
      ring
  strand_mem_openCube r s hs h :=
    flipHeight_mem_openCube (D.strand_mem_openCube r s hs fun e he =>
      h e ⟨he.1, fun c top => he.2 c (!top)⟩)
  plaque_mem_openCube c q hq :=
    flipHeight_mem_openCube (D.plaque_mem_openCube c _ (flipSquare_mem hq))
  free_end b hb := by
    obtain ⟨top, x, hx, hcol, hdir, h1, h2, h3⟩ := D.free_end b (isFree_of_turnedGraph hb)
    refine ⟨!top, x, by cases top <;> exact hx, hcol, ?_, ?_, ?_, ?_⟩
    · rw [upward_turnedGraph, Bool.not_not, hdir]
    · show flipHeight (D.strand b.1 (level b.2)) = _
      rw [h1, flipHeight_level]
    · show turnVec (D.framing b.1 (level b.2)) = _
      rw [h2, turnVec_apply, neg_zero]
    · filter_upwards [h3] with s hs
      exact ⟨hs.1, hs.2.1, congrArg turnVec hs.2.2⟩

theorem figure_turnedDiagram (D : Diagram A B)
    (g : ∀ c, D.graph.baseColour D.colouring.ribbon c true ⟶
      D.graph.baseColour D.colouring.ribbon c false) :
    (turnedDiagram D g).figure =
      ((fun z => (flipHeight z.1, -turnVec z.2.1, turnVec z.2.2.1, z.2.2.2)) '' D.figure.1,
        range fun c => (flipHeight ∘ unitSquare.domRestrict (D.plaque c) ∘ turnSquare,
          Arrow.mk (g c))) := by
  refine Prod.ext ?_ ?_
  · ext w
    have hd : ∀ r s, deriv (flipHeight ∘ D.strand r) s = turnVec (deriv (D.strand r) s) :=
      fun r s => ((hasFDerivAt_flipHeight _).comp_hasDerivAt s
        ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt).deriv
    have ho : ∀ d : Bool, outward (!d) = -outward d := fun d => by cases d <;> simp [outward]
    have key : ∀ r s (α β γ : ℝ),
        ((flipHeight (D.strand r s), -turnVec
          ((α * outward (D.graph.dir r)) • deriv (D.strand r) s),
          turnVec (β • D.framing r s + γ • deriv (D.strand r) s), D.colouring.ribbon r) :
          (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =
        ((flipHeight ∘ D.strand r) s, (α * outward (!D.graph.dir r)) •
            deriv (flipHeight ∘ D.strand r) s,
          β • (turnVec ∘ D.framing r) s + γ • deriv (flipHeight ∘ D.strand r) s,
          D.colouring.ribbon r) := fun r s α β γ => by
      rw [hd, map_smul, map_add, map_smul, map_smul, ho, mul_neg, neg_smul]
      rfl
    constructor
    · rintro ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩
      exact ⟨_, ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩, key r s α β γ⟩
    · rintro ⟨_, ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩, rfl⟩
      exact ⟨r, s, hs, α, hα, β, hβ, γ, key r s α β γ⟩
  · exact congrArg range (funext fun c => Prod.ext rfl (Assembly.arrow_mk_eqToHom _ _ _))

/-- A point of a figure with its velocity negated. -/
def negTangent {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :
    Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨z.1, -z.2.1, z.2.2.1, z.2.2.2⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A map composed with the reflection of the height reads turned points as the turned images. -/
theorem pushPoint_comp_flipHeight {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ : ℝ × ℝ × ℝ → X}
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1) :
    pushPoint (φ ∘ flipHeight) (flipHeight w.1, -turnVec w.2.1, turnVec w.2.2.1, w.2.2.2) =
      negTangent (pushPoint φ w) := by
  have hv : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (φ ∘ flipHeight)
      (flipHeight w.1) (turnVec v) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ w.1 v := fun v => by
    rw [mfderiv_comp (flipHeight w.1) (by rwa [flipHeight_flipHeight])
      (hasFDerivAt_flipHeight _).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      (hasFDerivAt_flipHeight _).fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (flipHeight (flipHeight w.1))
      (turnVec (turnVec v)) = _
    rw [flipHeight_flipHeight, turnVec_turnVec]
  refine figurePoint_ext (congrArg φ (flipHeight_flipHeight _)) ?_ (hv _) _
  exact (map_neg _ _).trans (congrArg Neg.neg (hv _))

end BordismPresentation.ModularFunctor
