import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimMap
import Mathlib.Order.Hom.Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Topology.Homeomorph.Defs

/-!
# Homotopy colimits of diagrams with trivial spaces outside a lower set

Let an order embedding of posets have a lower set as its range, and let a homotopy coherent
diagram on the larger poset have one-point spaces outside it. If its restriction to the smaller
poset is a given diagram, the homotopy colimits of the two are based homeomorphic. An order
isomorphism is the case of a range that is everything.
-/

noncomputable section

namespace Canon.LinkHomology.HomotopyCoherentDiagram

open scoped unitInterval
open Set

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] (φ : P ↪o Q)

/-- The image of a chain under an order embedding. -/
def imageChain (C : ChainBelow P) : ChainBelow Q :=
  ⟨φ C.top, C.length, φ ∘ C.vertices, fun i => φ.strictMono (C.lt_top i),
    fun i j h => φ.strictMono (C.anti i j h)⟩

/-- A chain with top in the lower set comes from the smaller poset. -/
theorem exists_imageChain_eq (hlow : IsLowerSet (range φ)) (C' : ChainBelow Q)
    (h : C'.top ∈ range φ) : ∃ C, imageChain φ C = C' := by
  obtain ⟨x', m, c', h₁, h₂⟩ := C'
  obtain ⟨x, rfl⟩ : x' ∈ range φ := h
  choose c hc using fun i => hlow (h₁ i).le ⟨x, rfl⟩
  obtain rfl : φ ∘ c = c' := funext hc
  exact ⟨⟨x, m, c, fun i => φ.lt_iff_lt.1 (h₁ i), fun i j hij => φ.lt_iff_lt.1 (h₂ i j hij)⟩, rfl⟩

variable {D : HomotopyCoherentDiagram P} {E : HomotopyCoherentDiagram Q}
  (ψ : ∀ x, D.space x ≃ₜ E.space (φ x))

/-- The image of a point of a cell. -/
def imageCell : D.Cells → E.Cells :=
  Sum.map (fun z => ⟨imageChain φ z.1, z.2.1, ψ _ z.2.2⟩) id

/-- Different points of cells have different images. -/
theorem imageCell_injective : Function.Injective (imageCell φ ψ) := by
  rintro (⟨⟨x, m, c, hc⟩, t, p⟩ | u) (⟨⟨x', m', c', hc'⟩, t', p'⟩ | u') h
  · obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 (Sum.inl.inj h)
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 h₁
    obtain rfl := φ.injective e₁
    obtain ⟨rfl, e₃⟩ := Sigma.mk.inj_iff.1 (eq_of_heq e₂)
    obtain rfl : c = c' := φ.injective.comp_left (congrArg Subtype.val (eq_of_heq e₃))
    obtain ⟨rfl, hp⟩ := Prod.mk.inj (eq_of_heq h₂)
    obtain rfl := (ψ x).injective hp
    rfl
  · cases h
  · cases h
  · rfl

open Classical in
/-- The point of the smaller homotopy colimit that lies under a point of a cell. -/
def cellPreimage (a : E.Cells) : Quot D.CellRel :=
  if h : ∃ b, imageCell φ ψ b = a then Quot.mk _ h.choose else Quot.mk _ (.inr PUnit.unit)

/-- The point under the image of a point of a cell is its class. -/
theorem cellPreimage_image (b : D.Cells) : cellPreimage φ ψ (imageCell φ ψ b) = Quot.mk _ b := by
  have h : ∃ b', imageCell φ ψ b' = imageCell φ ψ b := ⟨b, rfl⟩
  rw [cellPreimage, dif_pos h, imageCell_injective φ ψ h.choose_spec]

/-- Cells over objects outside the lower set lie over the base point. -/
theorem cellPreimage_of_notMem {C' : ChainBelow Q} (h : C'.top ∉ range φ)
    (z : (Fin C'.length → I) × E.space C'.top) :
    cellPreimage φ ψ (.inl ⟨C', z⟩) = Hocolim.basePoint D := by
  refine dif_neg ?_
  rintro ⟨b | u, hb⟩
  · exact h ⟨b.1.top, congrArg (fun s => s.1.top) (Sum.inl.inj hb)⟩
  · cases hb

/-- A diagram with trivial spaces outside a lower set has the homotopy colimit of its restriction
to that set. -/
theorem exists_homeomorph_restriction (hlow : IsLowerSet (range φ))
    (hbase : ∀ x, ψ x (D.base x) = E.base (φ x))
    (hmap : ∀ {x y : P} {m : ℕ} {c : Fin m → P} (hc : IsChainBetween x c y) (t : Fin m → I)
      (p : D.space x) (hc' : IsChainBetween (φ x) (φ ∘ c) (φ y)),
      ψ y (D.map hc (t, p)) = E.map hc' (t, ψ x p))
    (htriv : ∀ x ∉ range φ, ∀ y : E.space x, y = E.base x) :
    ∃ h : D.Hocolim ≃ₜ E.Hocolim, h (Hocolim.basePoint D) = Hocolim.basePoint E := by
  have hcell : ∀ (C : ChainBelow P) (t : Fin C.length → I),
      imageCell φ ψ (.inl ⟨C, t, D.base C.top⟩) =
        .inl ⟨imageChain φ C, t, E.base (φ C.top)⟩ := fun C t =>
    congrArg (fun p => (Sum.inl ⟨imageChain φ C, t, p⟩ : E.Cells)) (hbase C.top)
  have hzero : ∀ (C' : ChainBelow Q) (t : Fin C'.length → I),
      cellPreimage φ ψ (.inl ⟨C', t, E.base C'.top⟩) = Hocolim.basePoint D := by
    intro C' t
    by_cases h : C'.top ∈ range φ
    · obtain ⟨C, rfl⟩ := exists_imageChain_eq φ hlow C' h
      exact ((congrArg (cellPreimage φ ψ) (hcell C t)).symm.trans (cellPreimage_image φ ψ _)).trans
        (cellClass_base C t)
    · exact cellPreimage_of_notMem φ ψ h _
  have hfwd : ∀ a b, D.CellRel a b →
      (Quot.mk _ (imageCell φ ψ a) : E.Hocolim) = Quot.mk _ (imageCell φ ψ b) := by
    rintro _ _ (⟨x, m, c, h₁, h₂, i, t, p, ht, rfl, rfl⟩ | ⟨C, i, t, p, ht, rfl, rfl⟩ |
      ⟨C, t, rfl, rfl⟩)
    · exact Quot.sound (.inl ⟨φ x, m, φ ∘ c, fun j => φ.strictMono (h₁ j),
        fun j l hjl => φ.strictMono (h₂ j l hjl), i, t, ψ x p, ht, rfl, rfl⟩)
    · refine Eq.trans (Quot.sound (.inr (.inl ⟨imageChain φ C, i, t, ψ _ p, ht, rfl, rfl⟩))) ?_
      exact congrArg (fun q => E.cellClass (imageChain φ (C.drop i)) (_, q))
        (hmap (C.isChainBetween_take i) _ p ((imageChain φ C).isChainBetween_take i)).symm
    · rw [hcell]
      exact cellClass_base (imageChain φ C) t
  have hbwd : ∀ a b, E.CellRel a b → cellPreimage φ ψ a = cellPreimage φ ψ b := by
    rintro _ _ (⟨x', m, c', h₁, h₂, i, t, p, ht, rfl, rfl⟩ | ⟨C', i, t, p, ht, rfl, rfl⟩ |
      ⟨C', t, rfl, rfl⟩)
    · by_cases h : x' ∈ range φ
      · obtain ⟨x, rfl⟩ := h
        choose c hc using fun j => hlow (h₁ j).le ⟨x, rfl⟩
        obtain rfl : φ ∘ c = c' := funext hc
        obtain ⟨p, rfl⟩ := (ψ x).surjective p
        have h₁' : ∀ j, c j < x := fun j => φ.lt_iff_lt.1 (h₁ j)
        have h₂' : ∀ j l, j < l → c l < c j := fun j l hjl => φ.lt_iff_lt.1 (h₂ j l hjl)
        exact ((cellPreimage_image φ ψ (.inl ⟨⟨x, m + 1, c, h₁', h₂'⟩, t, p⟩)).trans
          (Quot.sound (.inl ⟨x, m, c, h₁', h₂', i, t, p, ht, rfl, rfl⟩))).trans
          (cellPreimage_image φ ψ _).symm
      · exact (cellPreimage_of_notMem φ ψ (C' := ⟨x', m + 1, c', h₁, h₂⟩) h _).trans
          (cellPreimage_of_notMem φ ψ (C' := ChainBelow.removeNth c' h₁ h₂ i) h _).symm
    · by_cases h : C'.top ∈ range φ
      · obtain ⟨C, rfl⟩ := exists_imageChain_eq φ hlow C' h
        obtain ⟨p, rfl⟩ := (ψ C.top).surjective p
        refine ((cellPreimage_image φ ψ (.inl ⟨C, t, p⟩)).trans
          (Quot.sound (.inr (.inl ⟨C, i, t, p, ht, rfl, rfl⟩)))).trans
          ((cellPreimage_image φ ψ _).symm.trans ?_)
        exact congrArg (fun q => cellPreimage φ ψ (.inl ⟨imageChain φ (C.drop i), _, q⟩))
          (hmap (C.isChainBetween_take i) _ p ((imageChain φ C).isChainBetween_take i))
      · rw [htriv _ h p, E.map_base]
        exact (hzero C' t).trans (hzero (C'.drop i) _).symm
    · exact (hzero C' t).trans (cellPreimage_image φ ψ (.inr PUnit.unit)).symm
  refine ⟨{ toFun := Quot.lift (fun a => Quot.mk _ (imageCell φ ψ a)) hfwd
            invFun := Quot.lift (cellPreimage φ ψ) hbwd
            left_inv := Quot.ind fun a => cellPreimage_image φ ψ a
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, rfl⟩
  · refine Quot.ind ?_
    rintro (⟨C', z⟩ | u)
    · show Quot.lift (fun a => Quot.mk _ (imageCell φ ψ a)) hfwd (cellPreimage φ ψ _) = _
      by_cases h : C'.top ∈ range φ
      · obtain ⟨C, rfl⟩ := exists_imageChain_eq φ hlow C' h
        obtain ⟨t, p⟩ := z
        obtain ⟨p, rfl⟩ := (ψ C.top).surjective p
        exact congrArg _ (cellPreimage_image φ ψ (.inl ⟨C, t, p⟩))
      · obtain ⟨t, p⟩ := z
        rw [htriv _ h p, hzero]
        exact (cellClass_base C' t).symm
    · exact congrArg _ (cellPreimage_image φ ψ (.inr u))
  · refine continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.sumMap ?_ continuous_id))
    exact continuous_sigma fun C => (continuous_sigmaMk (i := imageChain φ C)).comp
      (continuous_fst.prodMk ((ψ C.top).continuous.comp continuous_snd))
  · refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_sigma fun C' => ?_,
      continuous_of_discreteTopology⟩)
    by_cases h : C'.top ∈ range φ
    · obtain ⟨C, rfl⟩ := exists_imageChain_eq φ hlow C' h
      refine ((D.cellClass C).continuous.comp (continuous_fst.prodMk
        ((ψ C.top).symm.continuous.comp continuous_snd))).congr fun z => ?_
      obtain ⟨t, p⟩ := z
      obtain ⟨p, rfl⟩ := (ψ C.top).surjective p
      exact (congrArg (fun q => D.cellClass C (t, q)) ((ψ C.top).symm_apply_apply p)).trans
        (cellPreimage_image φ ψ (.inl ⟨C, t, p⟩)).symm
    · exact continuous_const.congr fun z => (cellPreimage_of_notMem φ ψ h z).symm

end Canon.LinkHomology.HomotopyCoherentDiagram

end
