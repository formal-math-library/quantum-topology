/-
Exchanges of the heights of caps and cups.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ExchangeLoci
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientSwap
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CapPairSheaves
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingRelations
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CupAfterCapSheaves

/-!
# Exchanges of the heights of caps and cups

The composites of two distant caps, of two cups, and of a cap and a cup in either order have the
same outer loci, and their bundles go over to the same two bundles of the outer factors: on one side
by the identity, on the other moved by `z` or by moving coordinates up, whose weight is the
difference of the twists of the kernels.  So the kernels may be composed in either order.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_capKernel_capKernel`,
  `KernelCalculus.CautisKamnitzer.nonempty_cupKernel_cupKernel`
* `KernelCalculus.CautisKamnitzer.nonempty_capKernel_cupKernel`,
  `KernelCalculus.CautisKamnitzer.nonempty_cupKernel_capKernel` -/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open Chain

section Twists

variable {N a b b' c : ℕ} {ha : a ≤ N} {hb : b ≤ N} {hb' : b' ≤ N} {hc : c ≤ N} {d : ℤ}
  {w : Fin 2 → ℤ}

/-- Composites that are twists of isomorphic objects give isomorphic composites of the twisted
kernels when the twists agree. -/
theorem nonempty_kernelComp_iso_of_twists {m m' x y x' y' : ℤ}
    {K : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules}
    {L : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules}
    {K' : DerivedCategory ((chartDiagram hb' d w).prod (chartDiagram hc d w)).Modules}
    {L' : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb' d w)).Modules}
    {C C' : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hc d w)).Modules}
    (h : Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m).obj
      (kernelComp K L) ≅ C))
    (h' : Nonempty ((((chartDiagram ha d w).prod (chartDiagram hc d w)).derivedTwist m').obj
      (kernelComp K' L') ≅ C'))
    (e : Nonempty (C ≅ C')) (hm : y + x - m = y' + x' - m')
    {A : DerivedCategory ((chartDiagram hb d w).prod (chartDiagram hc d w)).Modules}
    {B : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules}
    {A' : DerivedCategory ((chartDiagram hb' d w).prod (chartDiagram hc d w)).Modules}
    {B' : DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb' d w)).Modules}
    (eA : A ≅ (shiftTwist _ 0 x).obj K) (eB : B ≅ (shiftTwist _ 0 y).obj L)
    (eA' : A' ≅ (shiftTwist _ 0 x').obj K') (eB' : B' ≅ (shiftTwist _ 0 y').obj L') :
    Nonempty (kernelComp A B ≅ kernelComp A' B') := by
  let X := (chartDiagram ha d w).prod (chartDiagram hc d w)
  exact ⟨((kernelConvolution ha hb hc d w).mapIso eA).app B ≪≫
    ((kernelConvolution ha hb hc d w).obj _).mapIso eB ≪≫
    kernelShiftTwistIso (zero_add 0) rfl _ _ ≪≫
    (X.derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _) ≪≫
    ((derivedTwistAddIso X (show m + (y + x - m) = y + x by ring)).app _).symm ≪≫
    (X.derivedTwist _).mapIso (h.some ≪≫ e.some ≪≫ h'.some.symm) ≪≫
    (derivedTwistAddIso X (show m' + (y + x - m) = y' + x' by omega)).app _ ≪≫
    (X.derivedTwist _).mapIso ((shiftFunctorZero _ ℤ).app _).symm ≪≫
    (kernelShiftTwistIso (zero_add 0) rfl _ _).symm ≪≫
    (((kernelConvolution ha hb' hc d w).mapIso eA').app B' ≪≫
      ((kernelConvolution ha hb' hc d w).obj _).mapIso eB').symm⟩

end Twists

variable {N n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (hn₄ : n + 2 + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

section Objects

variable (i l : ℕ) (hil : i + l ≤ n)

include hil in
/-- **Two caps in either order**, for the sheaves. -/
theorem nonempty_capObject_capObject {p : Fin (n + 2 + 1)} {q : Fin (n + 1)}
    {r : Fin (n + 2 + 1)} {s : Fin (n + 1)} (hp : p.val = i) (hq : q.val = i + l)
    (hr : r.val = i + l + 2) (hs : s.val = i) :
    ∃ C C' : DerivedCategory ((chartDiagram hn d w).prod (chartDiagram hn₄ d w)).Modules,
      Nonempty ((((chartDiagram hn d w).prod (chartDiagram hn₄ d w)).derivedTwist d).obj
        (kernelComp (capObject hn₄ hn₂ d w p)
          (capObject hn₂ hn d w q)) ≅ C) ∧
      Nonempty ((((chartDiagram hn d w).prod (chartDiagram hn₄ d w)).derivedTwist 0).obj
        (kernelComp (capObject hn₄ hn₂ d w r)
          (capObject hn₂ hn d w s)) ≅ C') ∧
      Nonempty (C ≅ C') := by
  obtain ⟨p, _⟩ := p; obtain rfl : i = p := hp.symm
  obtain ⟨q, _⟩ := q; obtain rfl : q = i + l := hq
  obtain ⟨r, _⟩ := r; obtain rfl : r = i + l + 2 := hr
  obtain ⟨s, _⟩ := s; obtain rfl : i = s := hs.symm
  refine ⟨_, _,
    nonempty_capObject_conv_capObject hn hn₂ hn₄ d w (Rel := capCapRelation N n i l) _ _
      (isClosedRelation_capCapRelation hil hn₄) (hasComponents_capCapIdeal d w hn hn₄)
      (fun _ _ _ _ => Iff.rfl) ⟨i + l + 2, by omega⟩ d (fun C _ => shiftUp C N)
      (fun _ _ _ _ g v => comp_shiftUp g v) (fun U v k hv => shiftUp_mem_piece d w hv)
      (fun C _ L K h r hr x hx => ?_) (fun C _ L K h c e c' e' hb hb' => ?_),
    nonempty_capObject_conv_capObject hn hn₂ hn₄ d w (Rel := capCapRelation N n i l) _ _
      (isClosedRelation_capCapRelation hil hn₄) (hasComponents_capCapIdeal d w hn hn₄)
      (fun _ _ _ _ => (exists_capRel_capRel_iff hil (by omega)).symm) ⟨i, by omega⟩ 0
      (fun C _ => LinearMap.id) (fun _ _ _ _ _ _ => rfl)
      (fun U v k hv j => by rw [add_zero]; exact hv j)
      (fun C _ L K h r hr x hx => ?_) (fun C _ L K h c e c' e' hb hb' => ?_),
    (Subquotient.nonempty_tensor_swap_iso _ _
      (fun h x hx => res_mem_locusIdeal hn hn₄ _ h x hx)
      (fun h x hx => res_mem_locusIdeal hn hn₄ _ h x hx) fun _ => rfl).map
      (DerivedCategory.singleFunctor _ 0).mapIso⟩
  · refine mem_of_shiftUp (show i + l + r ≤ n + 2 by omega) (by omega) ?_ hx
    rw [show i + l + 2 + r = i + l + r + 2 by omega]
    exact h.2 (i + l + r) (by simp only; omega) (by omega)
  · refine (isUnit_shiftUp (show i + l + 1 ≤ n + 2 by omega) (by omega) (fun r hr => ?_) hb hb').1
    rw [show i + l + 2 + r = i + l + r + 2 by omega]
    exact h.2 (i + l + r) (by simp only; omega) (by omega)
  · exact (h.1 (i + r) (by simp only; omega)).symm ▸ hx
  · exact (isUnit_of_member_eq (fun r hr => h.1 (i + r) (by simp only; omega)) hb hb').1

include hil in
/-- **Two cups in either order**, for the sheaves. -/
theorem nonempty_cupObject_cupObject {p : Fin (n + 1)} {q : Fin (n + 2 + 1)}
    {r : Fin (n + 1)} {s : Fin (n + 2 + 1)} (hp : p.val = i) (hq : q.val = i + l + 2)
    (hr : r.val = i + l) (hs : s.val = i) :
    ∃ C C' : DerivedCategory ((chartDiagram hn₄ d w).prod (chartDiagram hn d w)).Modules,
      Nonempty ((((chartDiagram hn₄ d w).prod (chartDiagram hn d w)).derivedTwist 0).obj
        (kernelComp (cupObject hn₂ hn d w p)
          (cupObject hn₄ hn₂ d w q)) ≅ C) ∧
      Nonempty ((((chartDiagram hn₄ d w).prod (chartDiagram hn d w)).derivedTwist (-d)).obj
        (kernelComp (cupObject hn₂ hn d w r)
          (cupObject hn₄ hn₂ d w s)) ≅ C') ∧
      Nonempty (C ≅ C') := by
  obtain ⟨p, _⟩ := p; obtain rfl : i = p := hp.symm
  obtain ⟨q, _⟩ := q; obtain rfl : q = i + l + 2 := hq
  obtain ⟨r, _⟩ := r; obtain rfl : r = i + l := hr
  obtain ⟨s, _⟩ := s; obtain rfl : i = s := hs.symm
  refine ⟨_, _,
    nonempty_cupObject_conv_cupObject hn hn₂ hn₄ d w (Rel := cupCupRelation N n i l) _ _
      (isClosedRelation_cupCupRelation hil hn₄) (hasComponents_cupCupIdeal d w hn hn₄)
      (fun _ _ _ _ => (exists_capRel_capRel_iff hil (by omega)).symm) ⟨i + 1, by omega⟩ 0
      (fun C _ => LinearMap.id) (fun _ _ _ _ _ _ => rfl)
      (fun U v k hv j => by rw [add_zero]; exact hv j)
      (fun C _ L K h r hr x hx => ?_) (fun C _ L K h c e c' e' hb hb' => ?_),
    nonempty_cupObject_conv_cupObject hn hn₂ hn₄ d w (Rel := cupCupRelation N n i l) _ _
      (isClosedRelation_cupCupRelation hil hn₄) (hasComponents_cupCupIdeal d w hn hn₄)
      (fun _ _ _ _ => Iff.rfl) ⟨i + l + 3, by omega⟩ (-d) (fun C _ => shiftUp C N)
      (fun _ _ _ _ g v => comp_shiftUp g v) (fun U v k hv => shiftUp_mem_piece_dual d w hv)
      (fun C _ L K h r hr x hx => ?_) (fun C _ L K h c e c' e' hb hb' => ?_),
    (Subquotient.nonempty_tensor_swap_iso _ _
      (fun h x hx => res_mem_locusIdeal hn₄ hn _ h x hx)
      (fun h x hx => res_mem_locusIdeal hn₄ hn _ h x hx) fun _ => rfl).map
      (DerivedCategory.singleFunctor _ 0).mapIso⟩
  · exact (h.1 (i + 1 + r) (by simp only; omega)).symm ▸ hx
  · exact (isUnit_of_member_eq (fun r hr => h.1 (i + 1 + r) (by simp only; omega)) hb hb').2
  · refine annihilator_shiftUp ?_ hx
    rw [show i + l + 3 + r = i + l + 1 + r + 2 by omega]
    exact h.2 (i + l + 1 + r) (by simp only; omega) (by omega)
  · refine (isUnit_shiftUp (show i + l + 1 + 1 ≤ n + 2 by omega) (by omega) (fun r hr => ?_)
      hb hb').2
    rw [show i + l + 3 + r = i + l + 1 + r + 2 by omega]
    exact h.2 (i + l + 1 + r) (by simp only; omega) (by omega)

include hil in
/-- **A cup above a cap on its left moved below it**, for the sheaves. -/
theorem nonempty_capObject_cupObject {p : Fin (n + 1)} {q : Fin (n + 1)}
    {r : Fin (n + 2 + 1)} {s : Fin (n + 2 + 1)} (hp : p.val = i) (hq : q.val = i + l)
    (hr : r.val = i + l + 2) (hs : s.val = i) :
    ∃ C C' : DerivedCategory ((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).Modules,
      Nonempty ((((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).derivedTwist 0).obj
        (kernelComp (capObject hn₂ hn d w p)
          (cupObject hn₂ hn d w q)) ≅ C) ∧
      Nonempty ((((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).derivedTwist (0 + d)).obj
        (kernelComp (cupObject hn₄ hn₂ d w r)
          (capObject hn₄ hn₂ d w s)) ≅ C') ∧
      Nonempty (C ≅ C') := by
  obtain ⟨p, _⟩ := p; obtain rfl : i = p := hp.symm
  obtain ⟨q, _⟩ := q; obtain rfl : q = i + l := hq
  obtain ⟨r, _⟩ := r; obtain rfl : r = i + l + 2 := hr
  obtain ⟨s, _⟩ := s; obtain rfl : i = s := hs.symm
  let Rel : ChainRelation N (n + 2) N (n + 2) := fun A _ M M' => CupCapRel i l M' M
  have hex : IsClosedRelation Rel := fun A _ M M' s t hM hM' =>
    isClosedRelation_cupCapRel hil hn₂ A M' M t s hM' hM
  have hc : ∀ U, HasComponents (X := (chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w))
      (locusIdeal hn₂ hn₂ Rel U) := fun U _ hx => component_mem_locusIdeal d w (Rel := Rel)
    (fun _ _ _ _ f _ _ h => CupCapRel.map hn₂ h f)
    (fun _ _ _ _ hu _ _ ⟨L, h₁, h₂⟩ => ⟨L.scale hu, h₁.scale hu, h₂.scale hu⟩) hx
  have short := nonempty_capObject_conv_cupObject_short hn hn₂ d w (Rel := Rel) ⟨i, by omega⟩
    ⟨i + l, by omega⟩ hex hc fun A _ M M' => exists_congr fun L => and_comm
  refine ⟨_, _, short.map fun e => (derivedTwistZeroIso _).app _ ≪≫ e,
    nonempty_cupObject_conv_capObject_long hn₂ hn₄ d w (Rel := Rel) _ _ (by simp only; omega)
      hex hc (fun A _ M M' K h h' =>
        (exists_cupRel_capRel_iff (j := i) (l := l) hil (by omega)).2 ⟨K, h', h⟩)
      (fun A _ M M' K K' h h' k k' => cupRel_capRel_unique hil h' h k' k)
      (fun A _ M M' v v' hM hM' h => ?_) ⟨i, by omega⟩ ⟨i + l + 1, by omega⟩ 0 d
      (fun C _ => LinearMap.id) (fun C _ => shift C N)
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ g v => shift_comp g v)
      (fun U v k hv j => by rw [add_zero]; exact hv j)
      (fun U v k hv => shift_mem_piece_dual d w hv)
      (fun C _ M' K h r hr x hx => ?_) (fun C _ M K h r hr x hx => ?_)
      (fun C _ M' K h c e c' e' hb hb' => ?_) (fun C _ M K h c e c' e' hb hb' => ?_),
    (Subquotient.nonempty_tensor_swap_iso _ _
      (fun h x hx => res_mem_locusIdeal hn₂ hn₂ _ h x hx)
      (fun h x hx => res_mem_locusIdeal hn₂ hn₂ _ h x hx) fun _ => rfl).map
      (DerivedCategory.singleFunctor _ 0).mapIso⟩
  · obtain ⟨K, h₁, h₂⟩ := (exists_cupRel_capRel_iff hil (by omega)).1 h
    refine ⟨K, h₂, h₁, h₂.exists_frame_right (by omega) hn₄ hM ?_⟩
    exact ⟨_, (h₁.1 (i + 1) (by omega)).symm ▸ hM'.isFramed_member (by omega)⟩
  · exact (h.1 (i + r) (by simp only; omega)) ▸ hx
  · refine annihilator_shift (show i + l + 1 + r ≤ n + 2 by omega) (by omega) ?_ hx
    rw [show i + l + 2 + 1 + r = i + l + 1 + r + 2 by omega]
    exact h.2 (i + l + 1 + r) (by simp only; omega) (by omega)
  · exact (isUnit_of_member_eq (fun r hr => (h.1 (i + r) (by simp only; omega)).symm) hb hb').1
  · refine (isUnit_shift (show i + l + 1 + 1 ≤ n + 2 by omega) (by omega) (fun r hr => ?_)
      hb' hb).2
    rw [show i + l + 2 + 1 + r = i + l + 1 + r + 2 by omega]
    exact h.2 (i + l + 1 + r) (by simp only; omega) (by omega)

include hil in
/-- **A cup above a cap on its right moved below it**, for the sheaves. -/
theorem nonempty_cupObject_capObject {p : Fin (n + 2 + 1)} {q : Fin (n + 2 + 1)}
    {r : Fin (n + 1)} {s : Fin (n + 1)} (hp : p.val = i) (hq : q.val = i + l + 2)
    (hr : r.val = i + l) (hs : s.val = i) :
    ∃ C C' : DerivedCategory ((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).Modules,
      Nonempty ((((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).derivedTwist (-d + 0)).obj
        (kernelComp (cupObject hn₄ hn₂ d w p)
          (capObject hn₄ hn₂ d w q)) ≅ C) ∧
      Nonempty ((((chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w)).derivedTwist 0).obj
        (kernelComp (capObject hn₂ hn d w r)
          (cupObject hn₂ hn d w s)) ≅ C') ∧
      Nonempty (C ≅ C') := by
  obtain ⟨p, _⟩ := p; obtain rfl : i = p := hp.symm
  obtain ⟨q, _⟩ := q; obtain rfl : q = i + l + 2 := hq
  obtain ⟨r, _⟩ := r; obtain rfl : r = i + l := hr
  obtain ⟨s, _⟩ := s; obtain rfl : i = s := hs.symm
  let Rel : ChainRelation N (n + 2) N (n + 2) := fun A _ M M' => CupCapRel i l M M'
  have hex : IsClosedRelation Rel := isClosedRelation_cupCapRel hil hn₂
  have hc : ∀ U, HasComponents (X := (chartDiagram hn₂ d w).prod (chartDiagram hn₂ d w))
      (locusIdeal hn₂ hn₂ Rel U) := hasComponents_cupCapIdeal d w hn₂
  have short := nonempty_capObject_conv_cupObject_short hn hn₂ d w (Rel := Rel)
    ⟨i + l, by omega⟩ ⟨i, by omega⟩ hex hc fun A _ M M' => Iff.rfl
  refine ⟨_, _,
    nonempty_cupObject_conv_capObject_long hn₂ hn₄ d w (Rel := Rel) _ _ (by simp only; omega)
      hex hc (fun A _ M M' K h h' =>
        (exists_cupRel_capRel_iff (j := i) (l := l) hil (by omega)).2 ⟨K, h, h'⟩)
      (fun A _ M M' K K' h h' k k' => cupRel_capRel_unique hil h h' k k')
      (fun A _ M M' v v' hM hM' h => ?_) ⟨i + l, by omega⟩ ⟨i + 1, by omega⟩ (-d) 0
      (fun C _ => shift C N) (fun C _ => LinearMap.id)
      (fun _ _ _ _ g v => shift_comp g v) (fun _ _ _ _ _ _ => rfl)
      (fun U v k hv => shift_mem_piece d w hv)
      (fun U v k hv j => by rw [add_zero]; exact hv j)
      (fun C _ M' K h r hr x hx => ?_) (fun C _ M K h r hr x hx => ?_)
      (fun C _ M' K h c e c' e' hb hb' => ?_) (fun C _ M K h c e c' e' hb hb' => ?_),
    short.map fun e => (derivedTwistZeroIso _).app _ ≪≫ e,
    (Subquotient.nonempty_tensor_swap_iso _ _
      (fun h x hx => res_mem_locusIdeal hn₂ hn₂ _ h x hx)
      (fun h x hx => res_mem_locusIdeal hn₂ hn₂ _ h x hx) fun _ => rfl).map
      (DerivedCategory.singleFunctor _ 0).mapIso⟩
  · obtain ⟨K, h₁, h₂⟩ := (exists_cupRel_capRel_iff hil (by omega)).1 h
    refine ⟨K, h₁, h₂, h₂.exists_frame_right (by omega) hn₄ hM' ?_⟩
    exact ⟨_, (h₁.1 (i + 1) (by omega)).symm ▸ hM.isFramed_member (by omega)⟩
  · have e := h.2 (i + l + r) (by simp only; omega) (by omega)
    rw [show i + l + r + 2 = i + l + 2 + r by omega] at e
    rw [e] at hx
    exact hx
  · exact (h.1 (i + 1 + r) (by simp only; omega)) ▸ hx
  · refine (isUnit_shift (show i + l + 1 ≤ n + 2 by omega) (by omega) (fun r hr => ?_) hb' hb).1
    rw [show i + l + 2 + r = i + l + r + 2 by omega]
    exact h.2 (i + l + r) (by simp only; omega) (by omega)
  · exact (isUnit_of_member_eq (fun r hr => (h.1 (i + 1 + r) (by simp only; omega)).symm)
      hb hb').2

end Objects

section Kernels

variable (i j : Fin (n + 1))

/-- **The kernels of two caps may be composed in either order.** -/
theorem nonempty_capKernel_capKernel (hij : i.val ≤ j.val) :
    Nonempty (kernelComp (capKernel w hn₂ hn₄ ⟨i.val, by omega⟩) (capKernel w hn hn₂ j) ≅
      kernelComp (capKernel w hn₂ hn₄ ⟨j.val + 2, by omega⟩) (capKernel w hn hn₂ i)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hij
  have key {p : Fin (n + 2 + 1)} {q : Fin (n + 1)} {r : Fin (n + 2 + 1)} {s : Fin (n + 1)}
      (hp : p.val = i.val) (hq : q.val = i.val + l) (hr : r.val = i.val + l + 2)
      (hs : s.val = i.val) :
      Nonempty (kernelComp (capKernel w hn₂ hn₄ p) (capKernel w hn hn₂ q) ≅
        kernelComp (capKernel w hn₂ hn₄ r) (capKernel w hn hn₂ s)) := by
    obtain ⟨C, C', hA, hB, e⟩ :=
      nonempty_capObject_capObject hn hn₂ hn₄ 2 w i.val l (by omega) hp hq hr hs
    exact nonempty_kernelComp_iso_of_twists hA hB e (by omega) (capKernelIso w hn₄ hn₂ _)
      (capKernelIso w hn₂ hn _) (capKernelIso w hn₄ hn₂ _) (capKernelIso w hn₂ hn _)
  exact key rfl hl (by simp only; omega) rfl

/-- **The kernels of two cups may be composed in either order.** -/
theorem nonempty_cupKernel_cupKernel (hij : i.val ≤ j.val) :
    Nonempty (kernelComp (cupKernel w hn₂ hn i) (cupKernel w hn₄ hn₂ ⟨j.val + 2, by omega⟩) ≅
      kernelComp (cupKernel w hn₂ hn j) (cupKernel w hn₄ hn₂ ⟨i.val, by omega⟩)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hij
  have key {p : Fin (n + 1)} {q : Fin (n + 2 + 1)} {r : Fin (n + 1)} {s : Fin (n + 2 + 1)}
      (hp : p.val = i.val) (hq : q.val = i.val + l + 2) (hr : r.val = i.val + l)
      (hs : s.val = i.val) :
      Nonempty (kernelComp (cupKernel w hn₂ hn p) (cupKernel w hn₄ hn₂ q) ≅
        kernelComp (cupKernel w hn₂ hn r) (cupKernel w hn₄ hn₂ s)) := by
    obtain ⟨C, C', hA, hB, e⟩ :=
      nonempty_cupObject_cupObject hn hn₂ hn₄ 2 w i.val l (by omega) hp hq hr hs
    exact nonempty_kernelComp_iso_of_twists hA hB e (by omega) (cupKernelIso w hn₂ hn _)
      (cupKernelIso w hn₄ hn₂ _) (cupKernelIso w hn₂ hn _) (cupKernelIso w hn₄ hn₂ _)
  exact key rfl (by simp only; omega) hl rfl

/-- **The kernels of a cup and a cap on its left may be composed in either order.** -/
theorem nonempty_capKernel_cupKernel (hij : i.val ≤ j.val) :
    Nonempty (kernelComp (capKernel w hn hn₂ i) (cupKernel w hn₂ hn j) ≅
      kernelComp (cupKernel w hn₄ hn₂ ⟨j.val + 2, by omega⟩)
        (capKernel w hn₂ hn₄ ⟨i.val, by omega⟩)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hij
  have key {p : Fin (n + 1)} {q : Fin (n + 1)} {r : Fin (n + 2 + 1)} {s : Fin (n + 2 + 1)}
      (hp : p.val = i.val) (hq : q.val = i.val + l) (hr : r.val = i.val + l + 2)
      (hs : s.val = i.val) :
      Nonempty (kernelComp (capKernel w hn hn₂ p) (cupKernel w hn₂ hn q) ≅
        kernelComp (cupKernel w hn₄ hn₂ r) (capKernel w hn₂ hn₄ s)) := by
    obtain ⟨C, C', hA, hB, e⟩ :=
      nonempty_capObject_cupObject hn hn₂ hn₄ 2 w i.val l (by omega) hp hq hr hs
    exact nonempty_kernelComp_iso_of_twists hA hB e (by omega) (capKernelIso w hn₂ hn _)
      (cupKernelIso w hn₂ hn _) (cupKernelIso w hn₄ hn₂ _) (capKernelIso w hn₄ hn₂ _)
  exact key rfl hl (by simp only; omega) rfl

/-- **The kernels of a cup and a cap on its right may be composed in either order.** -/
theorem nonempty_cupKernel_capKernel (hij : i.val ≤ j.val) :
    Nonempty (kernelComp (cupKernel w hn₄ hn₂ ⟨i.val, by omega⟩)
        (capKernel w hn₂ hn₄ ⟨j.val + 2, by omega⟩) ≅
      kernelComp (capKernel w hn hn₂ j) (cupKernel w hn₂ hn i)) := by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hij
  have key {p : Fin (n + 2 + 1)} {q : Fin (n + 2 + 1)} {r : Fin (n + 1)} {s : Fin (n + 1)}
      (hp : p.val = i.val) (hq : q.val = i.val + l + 2) (hr : r.val = i.val + l)
      (hs : s.val = i.val) :
      Nonempty (kernelComp (cupKernel w hn₄ hn₂ p) (capKernel w hn₂ hn₄ q) ≅
        kernelComp (capKernel w hn hn₂ r) (cupKernel w hn₂ hn s)) := by
    obtain ⟨C, C', hA, hB, e⟩ :=
      nonempty_cupObject_capObject hn hn₂ hn₄ 2 w i.val l (by omega) hp hq hr hs
    exact nonempty_kernelComp_iso_of_twists hA hB e (by omega) (cupKernelIso w hn₄ hn₂ _)
      (capKernelIso w hn₄ hn₂ _) (capKernelIso w hn₂ hn _) (cupKernelIso w hn₂ hn _)
  exact key rfl (by simp only; omega) hl rfl

end Kernels

end KernelCalculus.CautisKamnitzer

end
