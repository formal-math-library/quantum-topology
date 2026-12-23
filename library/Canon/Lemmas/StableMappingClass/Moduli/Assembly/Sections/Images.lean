/-
The images of the sections and of the gluing with all marks on the sphere.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology

/-!
# The images of the sections

A class of a stable curve is a value of a separating gluing exactly when a two-valued function
tells apart the branches of one node alone and has the two sides as values at the marks.  Such a
function passes up and down along a stabilisation, which locates the images of the sections
`M(1,1) → M(1,2) → M(1,3)` and of the gluing `M(1,1) × M(0,4) → M(1,3)` under the forgetful maps.

## Main definitions

* `IsSeparated`: one pair separates the marks into two given sides.

## Main results

* `mk_mem_range_glueSepMap_iff`: the values of a separating gluing.
* `nodes_ne_zero_of_mk_eq_glueSepMap`: they have nodes.
* `mem_range_of_forgetClass_mem_range_section`: over the first section lie the second and the
  gluing with all marks on the sphere.
* `mem_range_section_of_mem_range_tail`: these two meet over the first section alone.
* `mk_mem_range_section_of_forgetClass_two`: curves with a node over smooth ones.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n g₁ n₁ g₂ n₂ : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- One of the pairs `P` **separates** the marked points `m` into the sides `s`: a continuous
two-valued function tells apart that pair alone and has the values `s` at the marks. -/
def IsSeparated (P : Set (Sym2 X)) (m : Fin n → X) (s : Fin n → Bool) : Prop :=
  ∃ (F : X → Bool) (a b : X), Continuous F ∧ s(a, b) ∈ P ∧ F a = false ∧ F b = true ∧
    (∀ z ∈ P \ {s(a, b)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y) ∧ ∀ j, F (m j) = s j

/-- A separation carries over by a homeomorphism. -/
theorem IsSeparated.map {P : Set (Sym2 X)} {m : Fin n → X} {s : Fin n → Bool}
    (h : IsSeparated P m s) (f : X ≃ₜ Y) : IsSeparated (Sym2.map f '' P) (f ∘ m) s := by
  obtain ⟨F, a, b, hF, hab, ha, hb, hP, hm⟩ := h
  refine ⟨F ∘ f.symm, f a, f b, hF.comp f.symm.continuous, ⟨_, hab, rfl⟩,
    by simp [ha], by simp [hb], ?_, fun j => by simp [hm]⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hne⟩ x hx y hy
  obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
  simpa using hP z ⟨hz, fun h' => hne (congrArg (Sym2.map f) h')⟩ x' hx' y' hy' 

/-- A curve is separated as its presentations are. -/
theorem IsPresented.isSeparated_iff [ChartedSpace ℂ X] [RiemannSurface X]
    {C : StableNodalCurve g n} {P : Set (Sym2 X)} {m : Fin n → X} (h : IsPresented C P m)
    {s : Fin n → Bool} : IsSeparated C.nodePairs C.mark s ↔ IsSeparated P m s := by
  obtain ⟨e, he, hme⟩ := h
  have hm : C.mark = biholHomeomorph e ∘ m := funext hme
  constructor <;> intro hs
  · have := hs.map (biholHomeomorph e).symm
    rw [← he, hm, ← image_comp] at this
    simpa [comp_def, Sym2.map_map,
      show ∀ x, (biholHomeomorph e).symm (e.toEquiv x) = x from e.toEquiv.symm_apply_apply]
      using this
  · rw [hm, ← he]
    exact hs.map (biholHomeomorph e)

/-- A presentation of a curve presents every curve of the same class. -/
theorem IsPresented.of_mk_eq [ChartedSpace ℂ X] [RiemannSurface X] {C D : StableNodalCurve g n}
    {P : Set (Sym2 X)} {m : Fin n → X} (hD : IsPresented D P m)
    (h : StableNodalCurve.Moduli.mk D = StableNodalCurve.Moduli.mk C) : IsPresented C P m := by
  obtain ⟨e, he, hme⟩ := hD
  obtain ⟨f, hf, hmf⟩ := mk_eq_mk_iff.1 h
  refine ⟨biholTrans e f, ?_, fun j => ?_⟩
  · rw [← hf, ← he, ← image_comp]
    simp [biholTrans, Sym2.map_map, comp_def]
  · rw [hmf, hme]
    rfl

/-- The side of a label in a separating gluing. -/
theorem sepLeg_fst {ns : Bool → ℕ} (hn : ns false + ns true = n) (j : Fin n) :
    (sepLeg ns hn j).1 = decide (ns false ≤ (j : ℕ)) := by
  obtain ⟨t, rfl⟩ := (finSumFinEquiv.trans (finCongr hn)).surjective j
  rcases t with l | l <;> simp [sepLeg]

/-- A value of a separating gluing is separated by the new node. -/
theorem isSeparated_of_mk_eq_glueSepMap {h : g₁ + g₂ = g} {h' : n₁ + n₂ = n}
    {p : StableNodalCurve.Moduli g₁ (n₁ + 1) × StableNodalCurve.Moduli g₂ (n₂ + 1)}
    {C : StableNodalCurve g n} (hC : .mk C = glueSepMap h h' p) :
    IsSeparated C.nodePairs C.mark fun j => decide (n₁ ≤ (j : ℕ)) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨A, rfl⟩ := exists_mk_eq x
  obtain ⟨B, rfl⟩ := exists_mk_eq y
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (isPresented_self A) (isPresented_self B) h h'
  rw [(hP.of_mk_eq (hD.symm.trans hC.symm)).isSeparated_iff]
  refine ⟨Sum.elim (fun _ => false) fun _ => true, _, _,
    Continuous.sumElim continuous_const continuous_const, Or.inr rfl, rfl, rfl, ?_, fun j => ?_⟩
  · rintro z ⟨(⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | hz, hne⟩ x hx y hy
    rotate_left 2
    · exact absurd hz hne
    all_goals
      obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hy
      rfl
  · refine Eq.trans ?_ (sepLeg_fst (ns := fun v => cond v n₂ n₁) h' j)
    rw [sepLeg]
    dsimp only
    rcases finSumFinEquiv.symm (Fin.cast h'.symm j) with l | l <;> rfl

/-- **The values of a separating gluing have nodes.** -/
theorem nodes_ne_zero_of_mk_eq_glueSepMap {h : g₁ + g₂ = g} {h' : n₁ + n₂ = n}
    {p : StableNodalCurve.Moduli g₁ (n₁ + 1) × StableNodalCurve.Moduli g₂ (n₂ + 1)}
    {C : StableNodalCurve g n} (hC : .mk C = glueSepMap h h' p) : C.nodes ≠ 0 := fun h0 => by
  obtain ⟨_, _, _, -, hab, -⟩ := isSeparated_of_mk_eq_glueSepMap hC
  exact (nodePairs_eq_empty h0).subset hab

/-- **A separation with at most one mark on the first side cuts off that side in genus one.** -/
theorem exists_glueSepMap_eq_of_isSeparated (hn : n₁ + n₂ = n) (hn₁ : n₁ ≤ 1)
    (C : StableNodalCurve 1 n)
    (h : IsSeparated C.nodePairs C.mark fun j => decide (n₁ ≤ (j : ℕ))) :
    ∃ p, glueSepMap (g₁ := 1) (g₂ := 0) (Nat.add_zero 1) hn p = .mk C := by
  obtain ⟨F, a, b, hF, hab, ha, hb, hFP, hm⟩ := h
  obtain ⟨gs, hgs, Cs, hC⟩ := exists_isGluing_of_separated C hab F hF hFP
    (fun v => by cases v; exacts [ha, hb]) (ns := fun v => cond v n₂ n₁) hn
    fun j => (hm j).trans (sepLeg_fst (ns := fun v => cond v n₂ n₁) hn j).symm
  have h2 : 3 ≤ 2 * gs false + n₁ + 1 := by
    have := card_components_le (Cs false)
    simp only [cond_false] at this
    omega
  obtain rfl : gs = fun v => cond v 0 1 := funext fun v => by
    cases v
    · change gs false = 1
      omega
    · change gs true = 0
      omega
  exact ⟨(.mk (Cs false), .mk (Cs true)), glueSepMap_eq hgs hn hC⟩

/-- **The values of a separating gluing of type one and zero** are the separated classes. -/
theorem mk_mem_range_glueSepMap_iff (hn : n₁ + n₂ = n) (hn₁ : n₁ ≤ 1)
    (C : StableNodalCurve 1 n) :
    .mk C ∈ range (glueSepMap (g₁ := 1) (g₂ := 0) (Nat.add_zero 1) hn) ↔
      IsSeparated C.nodePairs C.mark fun j => decide (n₁ ≤ (j : ℕ)) :=
  ⟨fun ⟨_, hp⟩ => isSeparated_of_mk_eq_glueSepMap hp.symm,
    exists_glueSepMap_eq_of_isSeparated hn hn₁ C⟩

/-- The section at a point has all the values of the gluing of three-pointed spheres. -/
theorem range_section_eq (h : g₁ + 0 = g) (h' : n₁ + 2 = n) (B : StableNodalCurve 0 3) :
    (range fun x => glueSepMap (g₂ := 0) (n₂ := 2) h h' (x, .mk B)) =
      range (glueSepMap h h') := by
  refine Subset.antisymm (range_subset_iff.2 fun x => mem_range_self _)
    (range_subset_iff.2 fun p => ⟨p.1, ?_⟩)
  have := subsingleton_moduli_zero_three
  rw [Subsingleton.elim (StableNodalCurve.Moduli.mk B) p.2]

/-- The special points of a component to contract, besides the forgotten one, are at most two. -/
theorem eq_or_eq_of_mem_otherSpecial {C' : StableNodalCurve g (n + 1)}
    (hc : ((range C'.mark ∪ C'.branchSet) ∩
      connectedComponent (C'.mark (Fin.last n))).ncard = 3)
    {x y z : C'.carrier} (hx : x ∈ otherSpecial C') (hy : y ∈ otherSpecial C') (hxy : x ≠ y)
    (hz : z ∈ otherSpecial C') : z = x ∨ z = y := by
  rw [ncard_special_eq] at hc
  obtain ⟨u, v, -, hS⟩ := ncard_eq_two.1 (show (otherSpecial C').ncard = 2 by omega)
  simp only [hS, mem_insert_iff, mem_singleton_iff] at hx hy hz
  grind

/-- **A separation of a stabilisation lifts.** -/
theorem isSeparated_of_isStabilisation {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} (hC : C'.IsStabilisation C) {s : Fin n → Bool}
    (hs : IsSeparated C.nodePairs C.mark s) :
    ∃ c, IsSeparated C'.nodePairs C'.mark (Fin.snoc s c) := by
  classical
  obtain ⟨i, -, hio, ⟨hsurj, hn, hm⟩ | ⟨P, hP, -, hc, hr, hn, hm⟩⟩ := hC
  · obtain ⟨F, a, b, hF, hab, ha, hb, hFP, hFm⟩ :=
      hs.map (hio.isEmbedding.toHomeomorphOfSurjective hsurj)
    refine ⟨F (C'.mark (Fin.last n)), F, a, b, hF, hn ▸ hab, ha, hb, hn ▸ hFP, fun j => ?_⟩
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j => rw [Fin.snoc_castSucc, hm]; exact hFm j
  obtain ⟨F, a, b, hF, hab, ha, hb, hFP, hFm⟩ := hs
  have : Nonempty C.carrier := ⟨a⟩
  have hPo : IsOpen P := hP ▸ (isClopen_component C' _).isOpen
  have hout : ∀ x, i x ∉ P := fun x => (Set.ext_iff.1 hr _).1 (mem_range_self x)
  have hinv : ∀ y, y ∉ P → ∃ x, i x = y := fun y hy => (Set.ext_iff.1 hr y).2 hy
  let c : Bool := decide (∃ p ∈ P, ∃ x, s(i x, p) ∈ C'.nodePairs ∧ F x = true)
  let G : C'.carrier → Bool := fun y => if y ∈ P then c else F (invFun i y)
  have hGi : ∀ x, G (i x) = F x := fun x =>
    (if_neg (hout x)).trans (congrArg F (leftInverse_invFun hio.injective x))
  have hGP : ∀ p ∈ P, G p = c := fun p hp => if_pos hp
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ P
    · exact (continuousAt_const (y := c)).congr
        (mem_of_superset (hPo.mem_nhds hy) fun w hw => (hGP w hw).symm)
    · obtain ⟨x, rfl⟩ := hinv y hy
      rw [← hio.continuousAt_iff]
      exact hF.continuousAt.congr (Eventually.of_forall fun w => (hGi w).symm)
  have hspec : ∀ {u p}, s(u, p) ∈ C'.nodePairs → p ∈ P → p ∈ otherSpecial C' := fun h hp =>
    ⟨Or.inr (mem_branchSet_iff.2 ⟨_, h, Sym2.mem_mk_right _ _⟩), hP ▸ hp⟩
  -- a pair leaving the contracted component between the two sides ends at `a`
  have hedge : ∀ {x p}, p ∈ P → s(i x, p) ∈ C'.nodePairs → F x ≠ c →
      x = a ∧ c = true ∧ ∃ q ∈ P, q ≠ p ∧ s(i b, q) ∈ C'.nodePairs := by
    intro x p hp hxp hne
    have hFx : F x = false := by
      refine eq_false_of_ne_true fun hx => hne (hx.trans ?_)
      exact (decide_eq_true ⟨p, hp, x, hxp, hx⟩).symm
    have hct : c = true := by
      cases hcv : c
      · exact absurd (hFx.trans hcv.symm) hne
      · rfl
    obtain ⟨q, hq, x', hxq, hx'⟩ := of_decide_eq_true hct
    have hqp : q ≠ p := fun h => by
      subst h
      have := hio.injective (eq_of_pairs hxq hxp)
      rw [this, hFx] at hx'
      exact Bool.false_ne_true hx'
    obtain ⟨w, hw, hwe⟩ : s(i x, i x') ∈ Sym2.map i '' C.nodePairs := by
      rw [hn]
      exact Or.inr ⟨_, _, p, q, hp, hq, hqp.symm, hout x, hout x', hxp, hxq, rfl⟩
    obtain rfl : w = s(x, x') := Sym2.map.injective hio.injective hwe
    have he : s(x, x') = s(a, b) := by
      by_contra he
      have := hFP _ ⟨hw, he⟩ x (Sym2.mem_mk_left _ _) x' (Sym2.mem_mk_right _ _)
      rw [hFx, hx'] at this
      exact Bool.false_ne_true this
    rcases Sym2.eq_iff.1 he with ⟨hxa, hxb⟩ | ⟨hxb, -⟩
    · exact ⟨hxa, hct, q, hq, hqp, hxb ▸ hxq⟩
    · rw [hxb, hb] at hFx
      exact absurd hFx (by decide)
  -- every other pair has equal values
  have hclass : ∀ z ∈ C'.nodePairs, (∀ x ∈ z, ∀ y ∈ z, G x = G y) ∨
      z = s(i a, i b) ∨ ∃ p ∈ P, z = s(i a, p) ∧ c = true ∧
        ∃ q ∈ P, q ≠ p ∧ s(i b, q) ∈ C'.nodePairs := by
    intro z hz
    induction z using Sym2.ind with
    | h u v =>
      have key : ∀ u v, s(u, v) ∈ C'.nodePairs → u ∈ P → G u = G v ∨
          ∃ p ∈ P, s(u, v) = s(i a, p) ∧ c = true ∧
            ∃ q ∈ P, q ≠ p ∧ s(i b, q) ∈ C'.nodePairs := by
        intro u v huv hu
        by_cases hv : v ∈ P
        · exact Or.inl ((hGP u hu).trans (hGP v hv).symm)
        obtain ⟨x, rfl⟩ := hinv v hv
        by_cases hx : F x = c
        · exact Or.inl ((hGP u hu).trans ((hGi x).trans hx).symm)
        obtain ⟨rfl, hrest⟩ := hedge hu (Sym2.eq_swap ▸ huv) hx
        exact Or.inr ⟨u, hu, Sym2.eq_swap, hrest⟩
      suffices G u = G v ∨ s(u, v) = s(i a, i b) ∨ ∃ p ∈ P, s(u, v) = s(i a, p) ∧ c = true ∧
          ∃ q ∈ P, q ≠ p ∧ s(i b, q) ∈ C'.nodePairs by
        refine this.imp_left fun h x hx y hy => ?_
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
        exacts [rfl, h, h.symm, rfl]
      by_cases hu : u ∈ P
      · exact (key u v hz hu).imp_right Or.inr
      by_cases hv : v ∈ P
      · rcases key v u (Sym2.eq_swap ▸ hz) hv with h | h
        · exact Or.inl h.symm
        · rw [Sym2.eq_swap]
          exact Or.inr (Or.inr h)
      obtain ⟨x, rfl⟩ := hinv u hu
      obtain ⟨y, rfl⟩ := hinv v hv
      obtain ⟨w, hw, hwe⟩ : s(i x, i y) ∈ Sym2.map i '' C.nodePairs := by
        rw [hn]
        exact Or.inl ⟨hz, fun p hp => (Sym2.mem_iff.1 hp).elim (fun h => h ▸ hu) fun h => h ▸ hv⟩
      obtain rfl : w = s(x, y) := Sym2.map.injective hio.injective hwe
      by_cases he : s(x, y) = s(a, b)
      · exact Or.inr (Or.inl (congrArg (Sym2.map i) he))
      · exact Or.inl ((hGi x).trans ((hFP _ ⟨hw, he⟩ x (Sym2.mem_mk_left _ _) y
          (Sym2.mem_mk_right _ _)).trans (hGi y).symm))
  refine ⟨G (C'.mark (Fin.last n)), ?_⟩
  have hmarks : ∀ j, G (C'.mark j) = (Fin.snoc s (G (C'.mark (Fin.last n))) :
      Fin (n + 1) → Bool) j := by
    intro j
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast j =>
      rw [Fin.snoc_castSucc, ← hFm j]
      rcases hm j with ⟨-, hj⟩ | ⟨hjP, p, hp, hjp⟩
      · rw [← hj, hGi]
      rw [hGP _ hjP]
      by_contra hne
      obtain ⟨-, -, q, hq, hqp, hbq⟩ := hedge hp hjp (Ne.symm hne)
      rcases eq_or_eq_of_mem_otherSpecial (hP ▸ hc) (hspec hjp hp) (hspec hbq hq) hqp.symm
        ⟨Or.inl ⟨j, rfl⟩, hP ▸ hjP⟩ with h | h
      · exact mark_notMem_branchSet C' _ (h ▸ mem_branchSet_iff.2 ⟨_, hjp, Sym2.mem_mk_right _ _⟩)
      · exact mark_notMem_branchSet C' _ (h ▸ mem_branchSet_iff.2 ⟨_, hbq, Sym2.mem_mk_right _ _⟩)
  -- the image of the separating node is a node, or is made from two of them
  have hnew : s(i a, i b) ∈ stabilisedPairs C' P := hn.subset (mem_image_of_mem (Sym2.map i) hab)
  rcases hnew with ⟨hz₀, -⟩ | ⟨u, v, p, q, hp, hq, hpq, hu, hv, hup, hvq, hz₀⟩
  · refine ⟨G, i a, i b, hG, hz₀, (hGi a).trans ha, (hGi b).trans hb, fun z hz => ?_, hmarks⟩
    rcases hclass z hz.1 with h | h | ⟨p, hp, rfl, -⟩
    · exact h
    · exact absurd h hz.2
    · refine absurd ?_ (hout b)
      have := eq_of_pairs (Sym2.eq_swap ▸ hz.1) (Sym2.eq_swap ▸ hz₀)
      exact this ▸ hp
  obtain ⟨p, q, hp, hq, hpq, hup, hvq⟩ : ∃ p q, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
      s(i a, p) ∈ C'.nodePairs ∧ s(i b, q) ∈ C'.nodePairs := by
    rcases Sym2.eq_iff.1 hz₀ with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    · exact ⟨p, q, hp, hq, hpq, hau ▸ hup, hbv ▸ hvq⟩
    · exact ⟨q, p, hq, hp, hpq.symm, hav ▸ hvq, hbu ▸ hup⟩
  have hct : c = true := decide_eq_true ⟨q, hq, b, hvq, hb⟩
  refine ⟨G, i a, p, hG, hup, (hGi a).trans ha, (hGP p hp).trans hct, fun z hz => ?_, hmarks⟩
  rcases hclass z hz.1 with h | rfl | ⟨p', -, rfl, -⟩
  · exact h
  · refine absurd ?_ (hout b)
    have := eq_of_pairs (Sym2.eq_swap ▸ hz.1) (Sym2.eq_swap ▸ hup)
    exact this ▸ hp
  · exact absurd (congrArg (fun t => s(i a, t))
      (eq_of_pairs (Sym2.eq_swap ▸ hz.1) (Sym2.eq_swap ▸ hup))) hz.2

/-- **A curve with a node over a smooth one** has one node, which cuts off the forgotten point and
one other mark. -/
theorem isSeparated_of_smooth_stabilisation (h : 2 < 2 * g + n)
    {C' : StableNodalCurve g (n + 1)} {C : StableNodalCurve g n} (hC : C'.IsStabilisation C)
    (hC0 : C.nodes = 0) (hC' : C'.nodes ≠ 0) :
    C'.nodes = 1 ∧ ∃ j, IsSeparated C'.nodePairs C'.mark
      (Fin.snoc (fun l => decide (l = j)) true) := by
  classical
  obtain ⟨i, -, -, ⟨-, hn, -⟩ | ⟨P, rfl, hg, hc, -, hn, -⟩⟩ := hC
  · rw [nodePairs_eq_empty hC0, image_empty] at hn
    exact absurd (ncard_nodePairs C' ▸ hn ▸ ncard_empty _) hC'
  rw [nodePairs_eq_empty hC0, image_empty] at hn
  rw [ncard_special_eq] at hc
  obtain ⟨a, r, hrS, hrb, har, haP, q, hqr, hS, hq⟩ :=
    exists_pair_data h hg (show (otherSpecial C').ncard = 2 by omega)
  set P := connectedComponent (C'.mark (Fin.last n))
  have hqS : q ∈ otherSpecial C' := by simp [hS]
  obtain ⟨j, rfl⟩ | ⟨-, b, hbq, -, hbP⟩ := hq
  swap
  · exact absurd (hn.ge (Or.inr ⟨a, b, r, q, hrS.2, hqS.2, hqr.symm, haP, hbP, har, hbq, rfl⟩))
      (notMem_empty _)
  have hall : C'.nodePairs = {s(a, r)} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 har)
    by_cases hzP : ∀ p ∈ z, p ∉ P
    · exact absurd (hn.ge (Or.inl ⟨hz, hzP⟩)) (notMem_empty _)
    push Not at hzP
    obtain ⟨p, hpz, hp⟩ := hzP
    have hpb : p ∈ C'.branchSet := mem_branchSet_iff.2 ⟨z, hz, hpz⟩
    rcases hS.subset (⟨Or.inr hpb, hp⟩ : p ∈ otherSpecial C') with rfl | rfl
    · exact eq_of_mem_nodePairs hz har hpz (Sym2.mem_mk_right _ _)
    · exact absurd hpb (mark_notMem_branchSet C' _)
  refine ⟨by rw [← ncard_nodePairs C', hall, ncard_singleton], j, P.boolIndicator, a, r,
    (continuous_boolIndicator_iff_isClopen P).2 (isClopen_component C' _), har,
    (Set.notMem_iff_boolIndicator _ _).1 haP, (Set.mem_iff_boolIndicator _ _).1 hrS.2,
    fun z hz => absurd (hall.subset hz.1) hz.2, fun l => ?_⟩
  induction l using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact (Set.mem_iff_boolIndicator _ _).1 mem_connectedComponent
  | cast l =>
    rw [Fin.snoc_castSucc]
    by_cases hl : l = j
    · rw [decide_eq_true hl, hl]
      exact (Set.mem_iff_boolIndicator _ _).1 hqS.2
    · rw [decide_eq_false hl]
      refine (Set.notMem_iff_boolIndicator _ _).1 fun hlP => hl ?_
      rcases hS.subset (⟨Or.inl ⟨l, rfl⟩, hlP⟩ : C'.mark l.castSucc ∈ otherSpecial C')
        with hl' | hl'
      · exact absurd hrb (hl' ▸ mark_notMem_branchSet C' _)
      · exact Fin.castSucc_injective n (C'.injective_mark hl')

/-- The class of a smooth stabilisation, from the forgetful map. -/
theorem exists_smooth_stabilisation (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1))
    {C : StableNodalCurve g n} (hq : forgetClass h (.mk C') = .mk C) (hC : C.nodes = 0) :
    ∃ C₁, C'.IsStabilisation C₁ ∧ C₁.nodes = 0 := by
  obtain ⟨C₁, hC₁⟩ := exists_isStabilisation h C'
  exact ⟨C₁, hC₁, (nodes_eq_of_mk_eq_mk ((forgetClass_eq h hC₁).symm.trans hq)).trans hC⟩

/-- **The classes over the first section** are on the second or have all marks on the sphere. -/
theorem mem_range_of_forgetClass_mem_range_section (h : 2 < 2 * 1 + 2) (B : StableNodalCurve 0 3)
    {w : StableNodalCurve.Moduli 1 3}
    (hw : forgetClass h (relabelMap 1 (finRotate 3)⁻¹ w) ∈ range fun x =>
      glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl (x, .mk B)) :
    w ∈ (range fun y => glueSepMap (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl
        (y, .mk B)) ∪
      range (glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 3) (Nat.add_zero 1) rfl) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq w
  obtain ⟨C', hC', hP⟩ := exists_presented_relabelMap (isPresented_self C) (finRotate 3)⁻¹
  obtain ⟨C₁, hC₁⟩ := exists_isStabilisation h C'
  rw [hC', forgetClass_eq h hC₁, range_section_eq,
    mk_mem_range_glueSepMap_iff _ (Nat.zero_le 1)] at hw
  obtain ⟨c, hc⟩ := isSeparated_of_isStabilisation hC₁ hw
  obtain ⟨F, a, b, hF, hab, ha, hb, hFP, hm⟩ := hP.isSeparated_iff.1 hc
  have h1 : F (C.mark 1) = true := hm 0
  have h2 : F (C.mark 2) = true := hm 1
  rw [mem_union, range_section_eq, mk_mem_range_glueSepMap_iff _ le_rfl,
    mk_mem_range_glueSepMap_iff _ (Nat.zero_le 1)]
  cases h0 : F (C.mark 0)
  · exact Or.inl ⟨F, a, b, hF, hab, ha, hb, hFP, fun j => by fin_cases j; exacts [h0, h1, h2]⟩
  · exact Or.inr ⟨F, a, b, hF, hab, ha, hb, hFP, fun j => by fin_cases j; exacts [h0, h1, h2]⟩

/-- **The second section meets the gluing with all marks on the sphere over the first alone.** -/
theorem mem_range_section_of_mem_range_tail (B : StableNodalCurve 0 3)
    {y : StableNodalCurve.Moduli 1 2}
    (hy : glueSepMap (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl (y, .mk B) ∈
      range (glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 3) (Nat.add_zero 1)
        (Nat.zero_add 3))) :
    y ∈ range fun x =>
      glueSepMap (g₁ := 1) (n₁ := 0) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl (x, .mk B) := by
  obtain ⟨C, rfl⟩ := exists_mk_eq y
  obtain ⟨D, hD, hP⟩ := exists_presented_glueSepMap (g := 1) (n := 3) (n₁ := 1) (n₂ := 2)
    (isPresented_self C) (isPresented_self B) (Nat.add_zero 1) rfl
  rw [hD, mk_mem_range_glueSepMap_iff _ (Nat.zero_le 1)] at hy
  obtain ⟨F, a, b, hF, hab, ha, hb, hFP, hm⟩ := hP.isSeparated_iff.1 hy
  have := connectedSpace_carrier_of_nodes_eq_zero B (smooth_of_zero_three B).1
  have hBe : B.nodePairs = ∅ := nodePairs_eq_empty (smooth_of_zero_three B).1
  have hm0 : F (Sum.inl (C.mark 0)) = true := hm 0
  have hB : ∀ x, F (Sum.inr x) = true := fun x =>
    (PreconnectedSpace.constant inferInstance (hF.comp continuous_inr) (x := x)
      (y := B.mark 0)).trans (hm 1)
  have hm1 : F (Sum.inl (C.mark 1)) = true := by
    by_contra hne
    have he : s(Sum.inl (C.mark 1), Sum.inr (B.mark 2)) = s(a, b) := by
      by_contra he
      exact hne ((hFP _ ⟨Or.inr rfl, he⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _)).trans
        (hB _))
    refine hne ((constant_of_eq_on_nodePairs C (hF.comp continuous_inl) (fun z hz x hx y hy => ?_)
      (C.mark 1) (C.mark 0)).trans hm0)
    refine hFP _ ⟨Or.inl (Or.inl ⟨z, hz, rfl⟩), fun hz' => ?_⟩ _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
      (Sym2.mem_map.2 ⟨y, hy, rfl⟩)
    have : Sum.inr (B.mark 2) ∈ Sym2.map Sum.inl z := by
      rw [show Sym2.map Sum.inl z = _ from hz', ← he]
      exact Sym2.mem_mk_right _ _
    obtain ⟨u, -, hu⟩ := Sym2.mem_map.1 this
    exact Sum.inl_ne_inr hu
  rw [range_section_eq, mk_mem_range_glueSepMap_iff _ (Nat.zero_le 1)]
  rcases hab with (⟨z, hz, hze⟩ | ⟨z, hz, -⟩) | hab
  rotate_left
  · exact absurd hz (hBe ▸ notMem_empty z)
  · rcases Sym2.eq_iff.1 hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd (ha.symm.trans hm1) Bool.false_ne_true
    · exact absurd (ha.symm.trans (hB _)) Bool.false_ne_true
  obtain ⟨a', -, rfl⟩ := Sym2.mem_map.1 (hze ▸ Sym2.mem_mk_left a b)
  obtain ⟨b', -, rfl⟩ := Sym2.mem_map.1 (hze ▸ Sym2.mem_mk_right (Sum.inl a') b)
  obtain rfl : z = s(a', b') := Sym2.map.injective Sum.inl_injective hze
  refine ⟨F ∘ Sum.inl, a', b', hF.comp continuous_inl, hz, ha, hb, fun w hw x hx y hy => ?_,
    fun j => by fin_cases j; exacts [hm0, hm1]⟩
  exact hFP _ ⟨Or.inl (Or.inl ⟨w, hw.1, rfl⟩), fun h => hw.2
    (Sym2.map.injective Sum.inl_injective h)⟩ _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) _
    (Sym2.mem_map.2 ⟨y, hy, rfl⟩)

/-- On a curve with one node two separations split the marks alike. -/
theorem IsSeparated.iff_of_nodes_eq_one {C : StableNodalCurve g n} (h1 : C.nodes = 1)
    {s t : Fin n → Bool} (hs : IsSeparated C.nodePairs C.mark s)
    (ht : IsSeparated C.nodePairs C.mark t) (j l : Fin n) : s j = s l ↔ t j = t l := by
  obtain ⟨F, a, b, hF, hab, ha, hb, -, hFm⟩ := hs
  obtain ⟨G, u, v, hG, huv, hu, hv, -, hGm⟩ := ht
  have hone : ∀ z ∈ C.nodePairs, z = s(a, b) := fun z hz =>
    (ncard_le_one_iff (finite_range _)).1 ((ncard_nodePairs C).trans h1).le hz hab
  have hconst := constant_of_eq_on_nodePairs C
    ((continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 == p.2)).comp (hF.prodMk hG))
    (fun z hz x hx y hy => by
      rw [hone z hz] at hx hy
      rcases Sym2.eq_iff.1 (hone _ huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl <;>
        simp [ha, hb, hu, hv])
    (C.mark j) (C.mark l)
  simp only [comp_def, hFm, hGm] at hconst
  revert hconst
  cases s j <;> cases s l <;> cases t j <;> cases t l <;> simp

/-- **Curves of type `(1, 3)` with a node over smooth ones**, whether the last point or the one
before it is forgotten, lie on the second section. -/
theorem mk_mem_range_section_of_forgetClass_two (h : 2 < 2 * 1 + 2) (B : StableNodalCurve 0 3)
    {C' : StableNodalCurve 1 3} (hC' : C'.nodes ≠ 0) {C D : StableNodalCurve 1 2}
    (hq : forgetClass h (.mk C') = .mk C) (hC : C.nodes = 0)
    (hq' : forgetClass h (relabelMap 1 (Equiv.swap 1 2) (.mk C')) = .mk D) (hD : D.nodes = 0) :
    .mk C' ∈ range fun y =>
      glueSepMap (g₁ := 1) (n₁ := 1) (g₂ := 0) (n₂ := 2) (Nat.add_zero 1) rfl (y, .mk B) := by
  obtain ⟨C₁, hC₁, hC₁0⟩ := exists_smooth_stabilisation h C' hq hC
  obtain ⟨h1, j, F, a, b, hF, hab, ha, hb, hFP, hm⟩ :=
    isSeparated_of_smooth_stabilisation h hC₁ hC₁0 hC'
  fin_cases j
  · exfalso
    obtain ⟨D', hD', hP⟩ := exists_presented_relabelMap (isPresented_self C') (Equiv.swap 1 2)
    rw [hD'] at hq'
    have hD1 : D'.nodes = 1 := hP.nodes_eq.trans ((ncard_nodePairs C').trans h1)
    obtain ⟨D₁, hD₁, hD₁0⟩ := exists_smooth_stabilisation h D' hq' hD
    obtain ⟨-, l, hl⟩ := isSeparated_of_smooth_stabilisation h hD₁ hD₁0 (hD1.symm ▸ one_ne_zero)
    have hs : IsSeparated D'.nodePairs D'.mark ![true, true, false] :=
      hP.isSeparated_iff.2 ⟨F, a, b, hF, hab, ha, hb, hFP,
        fun i => by fin_cases i; exacts [hm 0, hm 2, hm 1]⟩
    have := (hs.iff_of_nodes_eq_one hD1 hl 0 1).1 rfl
    fin_cases l <;> exact absurd this (by decide)
  · rw [range_section_eq, mk_mem_range_glueSepMap_iff _ le_rfl]
    exact ⟨F, a, b, hF, hab, ha, hb, hFP, fun l => by fin_cases l; exacts [hm 0, hm 1, hm 2]⟩

end StableMappingClass.Moduli
