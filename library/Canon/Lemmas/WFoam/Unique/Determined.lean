import Canon.Lemmas.WFoam.Unique.Value
import Canon.Lemmas.WFoam.Symbol.Generated
import Canon.Lemmas.WFoam.EndWens
import Canon.Lemmas.WFoam.ArrowOnSkeleton
import Canon.WFoam.Expansion

/-!
# The values on the generators determine a homomorphic expansion

Every valid foam diagram is glued from the crossings, the vertices, the caps in both directions
and the wen, and the cap pointing away is the cap after an orientation switch. So two families
that commute with the wiring diagrams and with this switch and have the same values on the
generators are equal, as is used in the proofs of Theorems 4.8 and 4.23 of Bar-Natan and Dancso,
*Finite type invariants of w-knotted objects II*.

* `WFoamB.IsHomomorphicExpansion.eq_of_gen`, `WFoamB.IsHomomorphicExpansionO.eq_of_gen`,
  `WFoamB.IsHomomorphicExpansionOn.eq_of_gen`.
-/

namespace WFoamB

open Diagram

namespace FoamValue

open ArrowSpace

variable {κ γ : Type} {M : Diagram Bool → Diagram Bool → Prop}
  {u : κ → Diagram Bool → Diagram Bool} {G : γ → Diagram Bool} {K : Type*} [Field K] {o : Bool}
  {c : κ → (End ⊕ End ⊕ End) ⊕ Unit} {allowed : κ → Prop}
  {Z Z' : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o}

/-- The wiring diagram without points and circles. -/
private def emptyWiring : WiringDiagram [] [] :=
  WiringDiagram.ofList [] 0 (by decide)

/-- The wiring diagram without points and circles acts as the identity on valid diagrams. -/
private theorem properOp_rewire_emptyWiring (d : Diagram Bool) :
    properOp (Diagram.rewire emptyWiring) d = d.proper := by
  have h : ∀ d : Diagram Bool, Diagram.rewire emptyWiring d = d := by
    intro d
    unfold Diagram.rewire
    split_ifs
    · have h0 : (ofWiring emptyWiring : Diagram Bool) = Diagram.empty := by decide
      rw [h0]
      have h1 : (Mark.map fun x => x) = id := funext fun x => by rcases x with (c | c) | c <;> rfl
      have h2 : (End.map (fun x => x) (fun x => x) fun x => x) = id :=
        funext fun x => by rcases x with i | ⟨v, l⟩ | c <;> rfl
      obtain ⟨e, v, k, s, l, ch⟩ := d
      simp [Diagram.juxt, Diagram.empty, Diagram.mk, Diagram.ends, Diagram.vertices, Diagram.caps,
        Diagram.strands, Diagram.loops, Diagram.chords, contractLast, h1, h2]
      rfl
    · rfl
  unfold properOp
  rw [h, if_pos (valid_proper d)]

/-- The two families have one value on the diagram. -/
private def Agree (Z Z' : ∀ β : (presentedSig M u G).Kind, (presented M u G).Obj β → ℕ → Raw K o)
    (d : Diagram Bool) : Prop :=
  ∃ y, HasValue Z d y ∧ HasValue Z' d y

/-- A generator on which the two families agree. -/
private theorem agree_gen {g : γ} {d : Diagram Bool} (hd : G g = d)
    (h : Z _ (presentedGen M u G g).2 = Z' _ (presentedGen M u G g).2) : Agree Z Z' d :=
  hd ▸ ⟨_, hasValue_gen g, h ▸ hasValue_gen g⟩

variable (hZ : IsOpCompatible c allowed Z) (hZ' : IsOpCompatible c allowed Z')
include hZ hZ'

/-- Agreement is closed under gluing when it holds for the generators. -/
private theorem closedUnderGluing_agree
    (hS : ∀ d d' : Diagram Bool, d.Valid → d'.Valid → Same d d' → M d d')
    (hc : ∀ s, Agree Z Z' (crossing s)) (hv : ∀ t a b e, Agree Z Z' (vertexOf t a b e))
    (hcap : Agree Z Z' cap) {i : κ} (hi : allowed i) (hu : u i cap = capOut) :
    ClosedUnderGluing (Agree Z Z') where
  same d d' hd hd' h := fun ⟨y, h1, h2⟩ =>
    ⟨y, h1.congr (Cong.of M u (hS d d' hd hd' h)), h2.congr (Cong.of M u (hS d d' hd hd' h))⟩
  juxt a b ha hb := fun ⟨ya, a1, a2⟩ ⟨yb, b1, b2⟩ => by
    have e : properOp (Diagram.rewire emptyWiring) (properJuxt a b) = Diagram.juxt a b := by
      rw [properOp_rewire_emptyWiring, proper_of_valid (valid_properJuxt a b),
        properJuxt_of_valid ha hb]
    exact ⟨_, e ▸ a1.rewire_two hZ emptyWiring b1, e ▸ a2.rewire_two hZ' emptyWiring b2⟩
  rewire ins out D d hd _ := fun ⟨y, h1, h2⟩ => by
    have e : properOp (Diagram.rewire D) d = Diagram.rewire D d :=
      properOp_of_valid hd (hd.rewire D)
    exact ⟨_, e ▸ h1.rewire hZ D, e ▸ h2.rewire hZ' D⟩
  empty := by
    have e : properOp (Diagram.rewire emptyWiring) (Diagram.empty : Diagram Bool) =
        Diagram.empty := by
      rw [properOp_rewire_emptyWiring, proper_empty]
    exact ⟨_, e ▸ hasValue_rewire_empty hZ emptyWiring, e ▸ hasValue_rewire_empty hZ' emptyWiring⟩
  crossing := hc
  vertex := hv
  cap := hcap
  capOut := by
    obtain ⟨y, h1, h2⟩ := hcap
    have e : properOp (u i) cap = capOut := by
      rw [properOp_of_valid (by decide) (by rw [hu]; exact valid_capOut), hu]
    exact ⟨_, e ▸ h1.aux hZ i hi, e ▸ h2.aux hZ' i hi⟩

/-- Two families that agree on the generators agree on every foam. -/
private theorem eq_of_agree
    (hS : ∀ d d' : Diagram Bool, d.Valid → d'.Valid → Same d d' → M d d')
    (hc : ∀ s, Agree Z Z' (crossing s)) (hv : ∀ t a b e, Agree Z Z' (vertexOf t a b e))
    (hcap : Agree Z Z' cap) {i : κ} (hi : allowed i) (hu : u i cap = capOut)
    (hgood : ∀ d, Generated G u d → d.Valid ∧ (Agree Z Z' WFoamB.wen ∨ d.WenFree)) : Z = Z' := by
  funext β x
  obtain ⟨d, hd, hdx⟩ := x.2.1
  obtain ⟨y, h1, h2⟩ :=
    (closedUnderGluing_agree hZ hZ' hS hc hv hcap hi hu).of_valid (hgood d hd).1 (hgood d hd).2
  rw [(hasValue_of_eq x hdx.symm).unique h1]
  exact ((hasValue_of_eq x hdx.symm).unique h2).symm

end FoamValue

open FoamValue

/-- **A homomorphic expansion of w-tangled foams is determined by its values on the
generators.** -/
theorem IsHomomorphicExpansion.eq_of_gen {K : Type*} [Field K]
    {Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : IsHomomorphicExpansion K Z) (hZ' : IsHomomorphicExpansion K Z')
    (h : ∀ g, Z _ (wTF.gen g).2 = Z' _ (wTF.gen g).2) : Z = Z' := by
  have hg := fun g => funext fun m => congrArg Subtype.val (congrFun (h g) m)
  have key := eq_of_agree (isOpCompatible_wTF hZ.2.1) (isOpCompatible_wTF hZ'.2.1)
    (fun a b ha hb hs => Or.inl ⟨ha, hb, Or.inl hs⟩)
    (fun s => agree_gen (g := Sum.inl (Sum.inl s)) rfl (hg _))
    (fun t a b e => agree_gen (g := Sum.inl (Sum.inr (Sum.inl (t, a, b, e)))) rfl (hg _))
    (agree_gen (g := Sum.inl (Sum.inr (Sum.inr ()))) rfl (hg _))
    (i := Sum.inl (End.cap 0)) trivial switchEdge_cap
    fun d hd => ⟨hd.valid ArrowSpace.foamGen_valid, Or.inl (agree_gen (g := Sum.inr ()) rfl (hg _))⟩
  exact funext fun β => funext fun x => funext fun m =>
    Subtype.ext (congrFun (congrFun (congrFun key β) x) m)

/-- **An expansion of orientable w-tangled foams that is homomorphic for the wiring diagrams and
the switch of the cap is determined by its values on the generators.** -/
theorem IsHomomorphicExpansionOn.eq_of_gen {K : Type*} [Field K] {P : Set oSkeletonSig.2.1}
    (hP : ∀ β, (∀ i s, β = Sum.inr (i, s) → i = Sum.inl (Sum.inl (End.cap 0))) → β ∈ P)
    {Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z) (hZ' : IsHomomorphicExpansionOn K P Z')
    (h : ∀ g, Z _ (wTFo.gen g).2 = Z' _ (wTFo.gen g).2) : Z = Z' := by
  have hg := fun g => funext fun m => congrArg Subtype.val (congrFun (h g) m)
  have key := eq_of_agree
    (isOpCompatible_wTFo (· = Sum.inl (Sum.inl (End.cap 0))) fun β a hb => hZ.2 β a (hP β hb))
    (isOpCompatible_wTFo (· = Sum.inl (Sum.inl (End.cap 0))) fun β a hb => hZ'.2 β a (hP β hb))
    (fun a b ha hb hs => ⟨ha, hb, Or.inl hs⟩)
    (fun s => agree_gen (g := Sum.inl s) rfl (hg _))
    (fun t a b e => agree_gen (g := Sum.inr (Sum.inl (t, a, b, e))) rfl (hg _))
    (agree_gen (g := Sum.inr (Sum.inr ())) rfl (hg _))
    (i := Sum.inl (Sum.inl (End.cap 0))) rfl switchEdge_cap
    fun d hd => ⟨hd.valid fun g => ArrowSpace.foamGen_valid _, Or.inr hd.wenFree_of_orientable⟩
  exact funext fun β => funext fun x => funext fun m =>
    Subtype.ext (congrFun (congrFun (congrFun key β) x) m)

/-- **A homomorphic expansion of orientable w-tangled foams is determined by its values on the
generators.** -/
theorem IsHomomorphicExpansionO.eq_of_gen {K : Type*} [Field K]
    {Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hZ' : IsHomomorphicExpansionO K Z')
    (h : ∀ g, Z _ (wTFo.gen g).2 = Z' _ (wTFo.gen g).2) : Z = Z' :=
  IsHomomorphicExpansionOn.eq_of_gen (P := Set.univ) (fun _ _ => Set.mem_univ _)
    ⟨hZ.1, fun β a _ => hZ.2 β a⟩ ⟨hZ'.1, fun β a _ => hZ'.2 β a⟩ h

end WFoamB
