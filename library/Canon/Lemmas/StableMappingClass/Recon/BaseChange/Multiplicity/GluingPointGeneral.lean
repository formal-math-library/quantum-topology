/-
General smooth families and products in the atlases of all types.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.GluingPresentations
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.FamilyAtlases

/-!
# General smooth families

The smooth curves are open and dense, so every nonempty open set of a product of spaces of curves
contains smooth families near which the weight of the image under a given map is constant.  In the
atlases of all types the spaces, their pairs and their triples stand for families of classes.

## Main results

* `isOpen_smoothLocus`, `dense_smoothLocus`: the smooth curves.
* `exists_general_mem`: general points of a dense open set.
* `FamilyAtlases.classProduct`, `classProduct_pair`, `classProduct_left`,
  `classProduct_right`: the spaces, pairs and triples.
* `FamilyAtlases.nonsepPresentation`, `labelPresentation`, `sepPresentation`: the gluing maps.
-/

open Set Function Topology Filter
open AlgebraicTopology StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- A class without nodes is that of a smooth curve. -/
private theorem setOf_moduliNodes_eq_zero :
    {x : StableNodalCurve.Moduli g n | moduliNodes x = 0} = {x : StableNodalCurve.Moduli g n |
      ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x} := by
  ext x
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  exact ⟨fun h => ⟨C, (moduliNodes_mk C).symm.trans h, rfl⟩,
    fun ⟨D, hD, he⟩ => show moduliNodes _ = 0 by rw [← he, moduliNodes_mk, hD]⟩

variable (M : ModuliIntersectionData.{1}) (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)

/-- The points of smooth curves. -/
def smoothLocus (g n : ℕ) : Set (M.space g n) :=
  {x | moduliNodes (e g n x) = 0}

/-- They form an open set. -/
theorem isOpen_smoothLocus (g n : ℕ) : IsOpen (smoothLocus M e g n) := by
  have h := (setOf_moduliNodes_eq_zero (g := g) (n := n)) ▸ isOpen_smooth
  exact h.preimage (e g n).continuous

/-- They are dense. -/
theorem dense_smoothLocus (g n : ℕ) : Dense (smoothLocus M e g n) := by
  have h := (setOf_moduliNodes_eq_zero (g := g) (n := n)) ▸ dense_smooth exists_modelFamily
  exact h.preimage (e g n).isOpenMap

/-- **A general point** of a dense open set in a nonempty open set. -/
theorem exists_general_mem {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y] {d : ℕ}
    {wY : Y → ℕ} {cY : Y → OrbifoldChart d Y} (hY : IsOrbifoldAtlas wY cY) (r : C(Z, Y))
    {U D : Set Z} (hU : IsOpen U) (hne : U.Nonempty) (hD : IsOpen D) (hd : Dense D) :
    ∃ z ∈ U ∩ D, ∀ᶠ z' in 𝓝 z, wY (r z') = wY (r z) :=
  exists_mem_eventually_weight_eq hY r (hU.inter hD) (hd.inter_open_nonempty U hU hne)

namespace FamilyAtlases

variable {M e} [∀ g n, T2Space (M.space g n)] [∀ g n, CompactSpace (M.space g n)]
  (A : FamilyAtlases M e) {g₁ n₁ g₂ n₂ g₃ n₃ d m : ℕ}

/-- **A space** stands for one class. -/
theorem classProduct (h : 2 < 2 * g + n) :
    ClassProduct (A.weight g n) (A.chart g n) (fun _ : Unit => g) (fun _ => n)
      fun w => (e g n).symm (w ()) :=
  ClassProduct.single (gs := fun _ => g) (ns := fun _ => n) (e g n) (A.isChartOf g n h)

/-- **A pair** stands for two, in either order. -/
theorem classProduct_pair_either {gs ns : Bool → ℕ} (b : Bool) (h : 2 < 2 * gs b + ns b)
    (h' : 2 < 2 * gs (!b) + ns (!b))
    (hd : 3 * gs b + ns b - 3 + (3 * gs (!b) + ns (!b) - 3) = m) :
    ClassProduct (A.pairWeight (gs b) (ns b) (gs (!b)) (ns (!b))) (A.pairChart hd) gs ns
      fun w => ((e _ _).symm (w b), (e _ _).symm (w (!b))) := by
  subst hd
  cases b
  · exact ClassProduct.prod (κ := fun _ => Unit) (Equiv.sigmaUnique Bool fun _ => Unit)
      (A.classProduct h) (A.classProduct h')
  · exact ClassProduct.prod (κ := fun _ => Unit)
      ((Equiv.sigmaUnique Bool fun _ => Unit).trans Equiv.boolNot)
      (A.classProduct h) (A.classProduct h')

/-- **A pair** stands for two. -/
theorem classProduct_pair {gs ns : Bool → ℕ} (h : ∀ b, 2 < 2 * gs b + ns b)
    (hd : 3 * gs false + ns false - 3 + (3 * gs true + ns true - 3) = m) :
    ClassProduct (A.pairWeight (gs false) (ns false) (gs true) (ns true)) (A.pairChart hd) gs ns
      fun w => ((e _ _).symm (w false), (e _ _).symm (w true)) :=
  A.classProduct_pair_either false (h false) (h true) hd

/-- The indices of a triple, the pair first. -/
abbrev LeftIndex : Type :=
  Σ b : Bool, cond b Unit Bool

/-- The indices of a triple, the pair last. -/
abbrev RightIndex : Type :=
  Σ b : Bool, cond b Bool Unit

/-- The indices of a pair and of a single space are finitely many. -/
@[instance_reducible]
def leftFintype : ∀ b : Bool, Fintype (cond b Unit Bool)
  | false => inferInstanceAs (Fintype Bool)
  | true => inferInstanceAs (Fintype Unit)

/-- The indices of a single space and of a pair are finitely many. -/
@[instance_reducible]
def rightFintype : ∀ b : Bool, Fintype (cond b Bool Unit)
  | false => inferInstanceAs (Fintype Unit)
  | true => inferInstanceAs (Fintype Bool)

attribute [local instance] leftFintype rightFintype

/-- **A triple, the pair first,** stands for three classes. -/
theorem classProduct_left {gs ns : LeftIndex → ℕ} (h : ∀ v, 2 < 2 * gs v + ns v)
    (hm : 3 * gs ⟨false, false⟩ + ns ⟨false, false⟩ - 3 + (3 * gs ⟨false, true⟩ +
      ns ⟨false, true⟩ - 3) + (3 * gs ⟨true, ()⟩ + ns ⟨true, ()⟩ - 3) = m) :
    ClassProduct (fun z => A.pairWeight (gs ⟨false, false⟩) (ns ⟨false, false⟩) (gs ⟨false, true⟩)
        (ns ⟨false, true⟩) z.1 * A.weight (gs ⟨true, ()⟩) (ns ⟨true, ()⟩) z.2)
      (fun z => hm ▸ (A.pairChart rfl z.1).prod (A.chart _ _ z.2)) gs ns
      fun w => (((e _ _).symm (w ⟨false, false⟩), (e _ _).symm (w ⟨false, true⟩)),
        (e _ _).symm (w ⟨true, ()⟩)) := by
  subst hm
  exact ClassProduct.prod (κ := fun b => cond b Unit Bool) (Equiv.refl _)
    (A.classProduct_pair (gs := fun u : Bool => gs ⟨false, u⟩)
      (ns := fun u : Bool => ns ⟨false, u⟩) (fun u => h _) rfl)
    (A.classProduct (h ⟨true, ()⟩))

/-- **A triple, the pair last,** stands for three classes. -/
theorem classProduct_right {gs ns : RightIndex → ℕ} (h : ∀ v, 2 < 2 * gs v + ns v)
    (hm : 3 * gs ⟨false, ()⟩ + ns ⟨false, ()⟩ - 3 + (3 * gs ⟨true, false⟩ +
      ns ⟨true, false⟩ - 3 + (3 * gs ⟨true, true⟩ + ns ⟨true, true⟩ - 3)) = m) :
    ClassProduct (fun z => A.weight (gs ⟨false, ()⟩) (ns ⟨false, ()⟩) z.1 *
        A.pairWeight (gs ⟨true, false⟩) (ns ⟨true, false⟩) (gs ⟨true, true⟩) (ns ⟨true, true⟩) z.2)
      (fun z => hm ▸ (A.chart _ _ z.1).prod (A.pairChart rfl z.2)) gs ns
      fun w => ((e _ _).symm (w ⟨false, ()⟩),
        ((e _ _).symm (w ⟨true, false⟩), (e _ _).symm (w ⟨true, true⟩))) := by
  subst hm
  exact ClassProduct.prod (κ := fun b => cond b Bool Unit) (Equiv.refl _)
    (A.classProduct (h ⟨false, ()⟩))
    (A.classProduct_pair (gs := fun u : Bool => gs ⟨true, u⟩)
      (ns := fun u : Bool => ns ⟨true, u⟩) (fun u => h _) rfl)

variable (he : IsGluingHomeomorph M e) {g' : ℕ}
include he

/-- **Non-separating gluing** is presented by its pattern. -/
def nonsepPresentation (h : g' + 1 = g) (hs : 2 < 2 * g' + (n + 2)) :
    GluingPresentation (e g n) (A.weight g' (n + 2)) (A.chart g' (n + 2))
      (M.glueNonsep (n := n) h).hom :=
  .ofPattern (isGluingPattern_nonsep h) (A.classProduct hs) (he.glueNonsep_eq_glueMap h)

/-- **Separating gluing** is presented by its pattern. -/
def sepPresentation (hg : g₁ + g₂ = g) (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hd : 3 * g₁ + (n₁ + 1) - 3 + (3 * g₂ + (n₂ + 1) - 3) = m) :
    GluingPresentation (e g n) (A.pairWeight g₁ (n₁ + 1) g₂ (n₂ + 1)) (A.pairChart hd)
      (M.glueSep hg hn).hom :=
  .ofPattern (isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) hg hn)
    (A.classProduct_pair (gs := fun b => cond b g₂ g₁) (ns := fun b => cond b n₂ n₁ + 1)
      (fun b => by cases b <;> assumption) hd)
    (he.glueSep_eq_glueMap hg hn)

/-- **Gluing with chosen labels** is presented by the permuted pattern. -/
def labelPresentation (hg : g₁ + g₂ = g) (l : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hd : 3 * g₁ + (n₁ + 1) - 3 + (3 * g₂ + (n₂ + 1) - 3) = m) :
    GluingPresentation (e g n) (A.pairWeight g₁ (n₁ + 1) g₂ (n₂ + 1)) (A.pairChart hd)
      (labelGlue M hg l) :=
  .ofPattern ((isGluingPattern_sep (fun b => cond b g₂ g₁) (fun b => cond b n₂ n₁) hg
      (card_labels l)).permLeg (labelPerm l))
    (A.classProduct_pair (gs := fun b => cond b g₂ g₁) (ns := fun b => cond b n₂ n₁ + 1)
      (fun b => by cases b <;> assumption) hd)
    (he.labelGlue_eq_glueMap hg l)

end FamilyAtlases

end StableMappingClass.Recon
