/-
Curves with one node which separates.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Sections.Images
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GluingLaws

/-!
# Curves with one separating node

On a curve with one node a separation determines the genera of its two sides, and two separations
are equal or exchange the sides.  So a curve with one node is a separating gluing of two smooth
curves exactly when it has a separation with the sides and the genera of the gluing, and near
such a class every curve with one node is one: the values of the gluings form finitely many
closed sets, and those through the class have the same separation.

## Main definitions

* `IsSplit P m s a b`: the only pair separates the marks into the sides `s` of genera `a`, `b`.

## Main results

* `IsSplit.eq_or_swap`: two splittings are equal or exchange the sides.
* `exists_glueSepMap_eq_of_isSplit`: recognition of the separating gluings of smooth curves.
* `eventually_exists_glueSepMap_eq`: nearby curves with one node are such gluings.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g' g₁ n₁ g₂ n₂ a b c d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The one pair of `P` **splits** the surface and the marked points `m` into the sides `s` of
genera `a` and `b`. -/
def IsSplit (P : Set (Sym2 X)) (m : Fin n → X) (s : Fin n → Bool) (a b : ℕ) : Prop :=
  ∃ (F : X → Bool) (p q : X), Continuous F ∧ P = {s(p, q)} ∧ F p = false ∧ F q = true ∧
    (∀ j, F (m j) = s j) ∧ Surface.genus {x // F x = false} = a ∧
      Surface.genus {x // F x = true} = b

/-- A splitting may be read from the other side. -/
theorem IsSplit.swap {P : Set (Sym2 X)} {m : Fin n → X} {s : Fin n → Bool}
    (h : IsSplit P m s a b) : IsSplit P m (fun j => !s j) b a := by
  obtain ⟨F, p, q, hF, hP, hp, hq, hm, ha, hb⟩ := h
  refine ⟨fun x => !F x, q, p, (continuous_of_discreteTopology (f := (! ·))).comp hF,
    hP.trans (by rw [Sym2.eq_swap]), by simp [hq], by simp [hp], fun j => by simp [hm],
    (genus_eq_of_homeomorph (Homeomorph.setCongr (s := {x | (!F x) = false})
      (t := {x | F x = true}) (by ext x; simp))).trans hb,
    (genus_eq_of_homeomorph (Homeomorph.setCongr (s := {x | (!F x) = true})
      (t := {x | F x = false}) (by ext x; simp))).trans ha⟩

/-- A splitting carries over by a homeomorphism. -/
theorem IsSplit.map {P : Set (Sym2 X)} {m : Fin n → X} {s : Fin n → Bool}
    (h : IsSplit P m s a b) (f : X ≃ₜ Y) : IsSplit (Sym2.map f '' P) (f ∘ m) s a b := by
  obtain ⟨F, p, q, hF, rfl, hp, hq, hm, ha, hb⟩ := h
  have key : ∀ v, Surface.genus {y // F (f.symm y) = v} = Surface.genus {x // F x = v} := fun v =>
    genus_eq_of_homeomorph (f.symm.subtype fun _ => Iff.rfl)
  exact ⟨F ∘ f.symm, f p, f q, hF.comp f.symm.continuous, image_singleton, by simp [hp],
    by simp [hq], fun j => by simp [hm], (key false).trans ha, (key true).trans hb⟩

/-- A curve is split as its presentations are. -/
theorem IsPresented.isSplit [ChartedSpace ℂ X] [RiemannSurface X] {C : StableNodalCurve g n}
    {P : Set (Sym2 X)} {m : Fin n → X} (h : IsPresented C P m) {s : Fin n → Bool}
    (hs : IsSplit P m s a b) : IsSplit C.nodePairs C.mark s a b := by
  obtain ⟨e, he, hme⟩ := h
  have hm : C.mark = biholHomeomorph e ∘ m := funext hme
  rw [← he, hm]
  exact hs.map (biholHomeomorph e)

/-- A splitting separates. -/
theorem IsSplit.isSeparated {P : Set (Sym2 X)} {m : Fin n → X} {s : Fin n → Bool}
    (h : IsSplit P m s a b) : IsSeparated P m s := by
  obtain ⟨F, p, q, hF, rfl, hp, hq, hm, -⟩ := h
  exact ⟨F, p, q, hF, rfl, hp, hq, fun z hz => absurd hz.1 hz.2, hm⟩

/-- A split curve has one node. -/
theorem IsSplit.nodes_eq_one {C : StableNodalCurve g n} {s : Fin n → Bool}
    (h : IsSplit C.nodePairs C.mark s a b) : C.nodes = 1 := by
  obtain ⟨F, p, q, -, hP, -⟩ := h
  rw [← ncard_nodePairs C, hP, ncard_singleton]

/-- **Two splittings of a curve** are equal or exchange the sides. -/
theorem IsSplit.eq_or_swap {C : StableNodalCurve g n} {s t : Fin n → Bool}
    (hs : IsSplit C.nodePairs C.mark s a b) (ht : IsSplit C.nodePairs C.mark t c d) :
    (t = s ∧ c = a ∧ d = b) ∨ ((t = fun j => !s j) ∧ c = b ∧ d = a) := by
  obtain ⟨F, p, q, hF, hP, hp, hq, hFm, rfl, rfl⟩ := hs
  obtain ⟨G, u, v, hG, hP', hu, hv, hGm, rfl, rfl⟩ := ht
  have hcases := Sym2.eq_iff.1 (singleton_injective (hP'.symm.trans hP))
  have hconst := fun x => constant_of_eq_on_nodePairs C
    ((continuous_of_discreteTopology (f := fun r : Bool × Bool => r.1 == r.2)).comp
      (hF.prodMk hG)) (fun z hz x hx y hy => by
      rw [hP, mem_singleton_iff] at hz
      rw [hz] at hx hy
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
        simp [hp, hq, hu, hv]) x p
  simp only [comp_apply, hp] at hconst
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl : G = F := funext fun x => by have := hconst x; simp_all
    exact Or.inl ⟨funext fun j => (hGm j).symm.trans (hFm j), rfl, rfl⟩
  · obtain rfl : G = fun x => !F x := funext fun x => by
      have := hconst x
      cases hx : F x <;> cases hx' : G x <;> simp_all
    exact Or.inr ⟨funext fun j => (hGm j).symm.trans (by simp [hFm]),
      genus_eq_of_homeomorph (Homeomorph.setCongr (s := {x | (!F x) = false})
        (t := {x | F x = true}) (by ext x; simp)),
      genus_eq_of_homeomorph (Homeomorph.setCongr (s := {x | (!F x) = true})
        (t := {x | F x = false}) (by ext x; simp))⟩

/-- **The values of a separating gluing with one node** are gluings of smooth curves, and split
by the sides and genera of the gluing. -/
theorem isSplit_of_mk_eq_relabelMap_glueSepMap {h : g₁ + g₂ = g} {h' : n₁ + n₂ = n}
    {σ : Equiv.Perm (Fin n)} {A : StableNodalCurve g₁ (n₁ + 1)}
    {B : StableNodalCurve g₂ (n₂ + 1)} {C : StableNodalCurve g n} (h1 : C.nodes = 1)
    (hC : .mk C = relabelMap g σ (glueSepMap h h' (.mk A, .mk B))) :
    A.nodes = 0 ∧ B.nodes = 0 ∧
      IsSplit C.nodePairs C.mark (fun j => decide (n₁ ≤ (σ.symm j : ℕ))) g₁ g₂ := by
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  obtain ⟨E, hE, hPE⟩ := exists_presented_relabelMap hP σ
  rw [hD, hE] at hC
  have hCP := hPE.of_mk_eq hC.symm
  set P := Sym2.map Sum.inl '' A.nodePairs ∪ Sym2.map Sum.inr '' B.nodePairs ∪
    {s(Sum.inl (A.mark (Fin.last n₁)), Sum.inr (B.mark (Fin.last n₂)))} with hPdef
  obtain ⟨z, hz⟩ := ncard_eq_one.1 (hCP.nodes_eq.symm.trans h1)
  have hone : ∀ w ∈ P,
      w = s(Sum.inl (A.mark (Fin.last n₁)), Sum.inr (B.mark (Fin.last n₂))) := fun w hw => by
    have hu : s(Sum.inl (A.mark (Fin.last n₁)), Sum.inr (B.mark (Fin.last n₂))) ∈ P := Or.inr rfl
    rw [hz, mem_singleton_iff] at hw hu
    exact hw.trans hu.symm
  have hA : A.nodes = 0 := by
    by_contra h0
    have he := hone _ (Or.inl (Or.inl (mem_image_of_mem _
      (mem_range_self (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin A.nodes)))))
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    simp at he
  have hB : B.nodes = 0 := by
    by_contra h0
    have he := hone _ (Or.inl (Or.inr (mem_image_of_mem _
      (mem_range_self (⟨0, Nat.pos_of_ne_zero h0⟩ : Fin B.nodes)))))
    rw [Sym2.map_mk, Sym2.eq_iff] at he
    simp at he
  let F : A.carrier ⊕ B.carrier → Bool := Sum.elim (fun _ => false) fun _ => true
  refine ⟨hA, hB, hCP.isSplit ⟨F, Sum.inl (A.mark (Fin.last n₁)), Sum.inr (B.mark (Fin.last n₂)),
    Continuous.sumElim continuous_const continuous_const, Set.ext fun w => ⟨hone w, fun hw =>
      Or.inr hw⟩, rfl, rfl, fun j => ?_, ?_, ?_⟩⟩
  · refine Eq.trans ?_ (sepLeg_fst (ns := fun v => cond v n₂ n₁) h' (σ.symm j))
    rw [sepLeg]
    dsimp only
    rcases finSumFinEquiv.symm (Fin.cast h'.symm (σ.symm j)) with l | l <;> rfl
  · refine Eq.trans (genus_eq_of_homeomorph ?_) (genus_carrier_of_nodes_eq_zero hA)
    exact ((IsEmbedding.inl (X := A.carrier) (Y := B.carrier)).toHomeomorph.trans
      (Homeomorph.setCongr (t := {x | F x = false})
        (by ext x; rcases x with x | x <;> simp [F]))).symm
  · refine Eq.trans (genus_eq_of_homeomorph ?_) (genus_carrier_of_nodes_eq_zero hB)
    exact ((IsEmbedding.inr (X := A.carrier) (Y := B.carrier)).toHomeomorph.trans
      (Homeomorph.setCongr (t := {x | F x = true})
        (by ext x; rcases x with x | x <;> simp [F]))).symm

/-- A gluing of two smooth curves has one node. -/
theorem nodes_eq_one_of_mk_eq_glueSepMap {h : g₁ + g₂ = g} {h' : n₁ + n₂ = n}
    {A : StableNodalCurve g₁ (n₁ + 1)} {B : StableNodalCurve g₂ (n₂ + 1)} (hA : A.nodes = 0)
    (hB : B.nodes = 0) {C : StableNodalCurve g n}
    (hC : .mk C = glueSepMap h h' (.mk A, .mk B)) : C.nodes = 1 := by
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  rw [(hP.of_mk_eq (hD.symm.trans hC.symm)).nodes_eq, nodePairs_eq_empty hA, nodePairs_eq_empty hB,
    image_empty, image_empty, empty_union, empty_union, ncard_singleton]

/-- A value of a non-separating gluing with one node does not split. -/
theorem not_isSplit_of_mk_eq_glueNonsepMap {h : g' + 1 = g}
    {x : StableNodalCurve.Moduli g' (n + 2)} {C : StableNodalCurve g n}
    (hC : .mk C = glueNonsepMap h x) (s : Fin n → Bool) (a b : ℕ) :
    ¬IsSplit C.nodePairs C.mark s a b := fun hs => by
  obtain ⟨C₀, rfl⟩ := exists_mk_eq x
  obtain ⟨D, hD, hP⟩ := exists_presented_glueNonsepMap (isPresented_self C₀) h
  rw [hD] at hC
  have hCP := hP.of_mk_eq hC.symm
  obtain ⟨F, p, q, hF, hpq, hp, hq, hFP, -⟩ := hCP.isSeparated_iff.1 hs.isSeparated
  obtain ⟨z, hz⟩ := ncard_eq_one.1 (hCP.nodes_eq.symm.trans hs.nodes_eq_one)
  have h0 : C₀.nodes = 0 := by
    by_contra h0
    have hw : s((C₀.node ⟨0, Nat.pos_of_ne_zero h0⟩).1, (C₀.node ⟨0, Nat.pos_of_ne_zero h0⟩).2) ∈
        C₀.nodePairs := mem_range_self _
    have hu : s(C₀.mark (Fin.last n).castSucc, C₀.mark (Fin.last (n + 1))) ∈
        C₀.nodePairs ∪ {s(C₀.mark (Fin.last n).castSucc, C₀.mark (Fin.last (n + 1)))} :=
      Or.inr rfl
    rw [hz, mem_singleton_iff] at hu
    have hwz : _ = z := hz.subset (Or.inl hw)
    exact mark_notMem_branchSet C₀ _ (mem_branchSet_iff.2
      ⟨_, hw, (hwz.trans hu.symm).symm ▸ Sym2.mem_mk_left _ _⟩)
  have := connectedSpace_carrier_of_nodes_eq_zero C₀ h0
  exact Bool.false_ne_true (hp.symm.trans
    ((PreconnectedSpace.constant inferInstance hF (x := p) (y := q)).trans hq))

/-- **Recognition**: a split curve is a separating gluing of smooth curves. -/
theorem exists_glueSepMap_eq_of_isSplit (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hn : 1 ≤ n)
    {C : StableNodalCurve g n}
    (hC : IsSplit C.nodePairs C.mark (fun j => decide (n₁ ≤ (j : ℕ))) g₁ g₂) :
    ∃ (A : StableNodalCurve g₁ (n₁ + 1)) (B : StableNodalCurve g₂ (n₂ + 1)),
      A.nodes = 0 ∧ B.nodes = 0 ∧ glueSepMap h h' (.mk A, .mk B) = .mk C := by
  obtain ⟨F, p, q, hF, hpq, hp, hq, hFP, hm⟩ := hC.isSeparated
  obtain ⟨gs, hgs, Cs, hCs⟩ := exists_isGluing_of_separated C hpq F hF hFP
    (fun v => by cases v; exacts [hp, hq]) (ns := fun v => cond v n₂ n₁) h'
    fun j => (hm j).trans (sepLeg_fst (ns := fun v => cond v n₂ n₁) h' j).symm
  obtain ⟨a, b, rfl⟩ : ∃ a b, gs = fun v => cond v b a :=
    ⟨gs false, gs true, funext fun v => by cases v <;> rfl⟩
  have he : glueSepMap (g₁ := a) (g₂ := b) hgs h' (.mk (Cs false), .mk (Cs true)) = .mk C :=
    glueSepMap_eq (gs := fun v => cond v b a) (ns := fun v => cond v n₂ n₁) hgs h' hCs
  obtain ⟨hA, hB, hsplit⟩ := isSplit_of_mk_eq_relabelMap_glueSepMap (σ := 1)
    (A := Cs false) (B := Cs true) hC.nodes_eq_one (by rw [relabelMap_one]; exact he.symm)
  rcases hC.eq_or_swap hsplit with ⟨-, rfl, rfl⟩ | ⟨hs, -, -⟩
  · exact ⟨Cs false, Cs true, hA, hB, he⟩
  · exact absurd (congrFun hs ⟨0, hn⟩) (by simp [Equiv.Perm.one_def])

/-- **Near a gluing of two smooth curves every curve with one node is such a gluing.** -/
theorem eventually_exists_glueSepMap_eq (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n) (hn : 1 ≤ n)
    {A : StableNodalCurve g₁ (n₁ + 1)} {B : StableNodalCurve g₂ (n₂ + 1)} (hA : A.nodes = 0)
    (hB : B.nodes = 0) :
    ∀ᶠ y in 𝓝 (glueSepMap h h' (.mk A, .mk B)), ∀ C : StableNodalCurve g n, C.nodes = 1 →
      .mk C = y → ∃ (A' : StableNodalCurve g₁ (n₁ + 1)) (B' : StableNodalCurve g₂ (n₂ + 1)),
        A'.nodes = 0 ∧ B'.nodes = 0 ∧ glueSepMap h h' (.mk A', .mk B') = y := by
  have := fun g n => compactSpace_moduli g n
  have := t2Space g n
  obtain ⟨C₀, hC₀, hP₀⟩ :=
    exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  have hone : C₀.nodes = 1 := nodes_eq_one_of_mk_eq_glueSepMap hA hB hC₀.symm
  obtain ⟨-, -, hsplit⟩ := isSplit_of_mk_eq_relabelMap_glueSepMap (σ := 1) hone
    (by rw [relabelMap_one]; exact hC₀.symm)
  set x := glueSepMap h h' (StableNodalCurve.Moduli.mk A, StableNodalCurve.Moduli.mk B)
  let R : (Σ (a : Fin (g + 1)) (c : Fin (n + 1)), Equiv.Perm (Fin n)) →
      Set (StableNodalCurve.Moduli g n) := fun i =>
    range fun p => relabelMap g i.2.2 (glueSepMap (g₁ := (i.1 : ℕ)) (g₂ := g - i.1)
      (n₁ := (i.2.1 : ℕ)) (n₂ := n - i.2.1) (Nat.add_sub_of_le (Nat.le_of_lt_succ i.1.2))
      (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2.1.2)) p)
  have hsep : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ R i → x ∈ R i := by
    refine eventually_all.2 fun i => ?_
    by_cases hx : x ∈ R i
    · exact Eventually.of_forall fun y _ => hx
    have hR : IsClosed (R i) :=
      (isCompact_range ((relabelMap g i.2.2).continuous.comp (map_continuous _))).isClosed
    exact (hR.isOpen_compl.eventually_mem hx).mono fun y hy hy' => absurd hy' hy
  have hns : ∀ᶠ y in 𝓝 x, ∀ g' (hg : g' + 1 = g) z, glueNonsepMap hg z ≠ y := by
    rcases g with _ | k
    · exact Eventually.of_forall fun y g' hg => absurd hg (by omega)
    have hR : IsClosed (range (glueNonsepMap (n := n) (rfl : k + 1 = k + 1))) :=
      (isCompact_range (map_continuous _)).isClosed
    have hx : x ∈ (range (glueNonsepMap (n := n) (rfl : k + 1 = k + 1)))ᶜ := fun ⟨z, hz⟩ =>
      not_isSplit_of_mk_eq_glueNonsepMap (hC₀.symm.trans hz.symm) _ _ _ hsplit
    refine (hR.isOpen_compl.eventually_mem hx).mono fun y hy g' hg z hz => ?_
    obtain rfl : g' = k := by omega
    exact hy ⟨z, hz⟩
  filter_upwards [hsep, hns] with y hsy hny C hC1 hCy
  rcases exists_isGluing_of_nodes_ne_zero C (by omega) with
    ⟨gs, ns, hgs, hns', Cs, C', σ, hC', hrel⟩ | ⟨g', hg, C₁, hC'⟩
  swap
  · exact absurd ((glueNonsepMap_eq hg hC').trans hCy) (hny g' hg _)
  obtain ⟨a, a', rfl⟩ : ∃ a a', gs = fun v => cond v a' a :=
    ⟨gs false, gs true, funext fun v => by cases v <;> rfl⟩
  obtain ⟨c, c', rfl⟩ : ∃ c c', ns = fun v => cond v c' c :=
    ⟨ns false, ns true, funext fun v => by cases v <;> rfl⟩
  simp only [cond_false, cond_true] at hgs hns'
  obtain rfl : a' = g - a := by omega
  obtain rfl : c' = n - c := by omega
  have he : .mk C = relabelMap g σ (glueSepMap (g₁ := a) (g₂ := g - a) (n₁ := c) (n₂ := n - c)
      hgs hns' (.mk (Cs false), .mk (Cs true))) := by
    rw [glueSepMap_eq (gs := fun v => cond v (g - a) a) (ns := fun v => cond v (n - c) c) hgs hns'
      hC', relabelMap_eq hrel]
  obtain ⟨p, hp⟩ := hsy ⟨⟨a, by omega⟩, ⟨c, by omega⟩, σ⟩ ⟨_, he.symm.trans hCy⟩
  obtain ⟨A₁, hA₁⟩ := exists_mk_eq p.1
  obtain ⟨B₁, hB₁⟩ := exists_mk_eq p.2
  obtain ⟨-, -, hx₁⟩ := isSplit_of_mk_eq_relabelMap_glueSepMap (σ := σ) (A := A₁) (B := B₁)
    (h := hgs) (h' := hns') hone (by rw [hA₁, hB₁]; exact (hp.trans hC₀).symm)
  obtain ⟨-, -, hy₁⟩ := isSplit_of_mk_eq_relabelMap_glueSepMap hC1 he
  obtain ⟨A', B', hA', hB', hAB⟩ : ∃ A' B', A'.nodes = 0 ∧ B'.nodes = 0 ∧
      glueSepMap h h' (.mk A', .mk B') = .mk C := by
    refine exists_glueSepMap_eq_of_isSplit h h' hn ?_
    rcases hsplit.eq_or_swap hx₁ with ⟨hs, ha, hb⟩ | ⟨hs, ha, hb⟩ <;> rw [hs, hb, ha] at hy₁
    · exact hy₁
    · have := hy₁.swap
      simp only [Bool.not_not] at this
      exact this
  exact ⟨A', B', hA', hB', hAB.trans hCy⟩

end StableMappingClass.Moduli
