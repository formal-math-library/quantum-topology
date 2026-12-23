import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Punctured
import Canon.Other.Proofs.Lemmas.Manifold.PushInterior
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.TopRegions
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Euler characteristic of a triangulated manifold

A compact 3-manifold with a glued triangulation of `t` tetrahedra, `e` edges and `v` interior
vertices has Euler characteristic `e - v - t`. Its interior less the interior vertices is covered
by the regions where two, three or four vertices are on top, which shrink onto edges, faces,
tetrahedra and their incidences; putting back a vertex costs one.

## Main results

* `Canon.GluedTriangulation.eulerCharacteristic_eq`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- Putting back an interior point of a 3-manifold lowers the Euler characteristic by one. -/
theorem HasEulerChar.insert_point [T1Space X] {A : Set X} (hA : IsOpen A) {a : X}
    (ha : a ∈ manifoldInterior 3 X) (haA : a ∉ A) (hins : IsOpen (insert a A)) {χ : ℤ}
    (h : HasEulerChar A χ) : HasEulerChar ↥(insert a A) (χ - 1) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.1
    (e.isOpen_inter_preimage_symm hins) (e a)
    ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact mem_insert a A⟩
  let f : ball (0 : EuclideanSpace ℝ (Fin 3)) r → X := fun v ↦ e.symm (e a + v)
  have hmem : ∀ v : ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      e a + v ∈ e.target ∩ e.symm ⁻¹' insert a A :=
    fun v ↦ hrt (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 v.2)
  have hf : IsOpenEmbedding f := by
    have h₁ : IsOpenEmbedding fun v : ball (0 : EuclideanSpace ℝ (Fin 3)) r ↦
        (⟨e a + v, (hmem v).1⟩ : e.target) :=
      .of_comp _ e.open_target.isOpenEmbedding_subtypeVal
        ((Homeomorph.addLeft (e a)).isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal)
    exact e.symm.isOpenEmbedding_restrict.comp h₁
  have hf0 : f ⟨0, mem_ball_self hr⟩ = a := by simp [f, e.left_inv he]
  have : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  have hB : HasEulerChar ↥(range f) 1 :=
    hasEulerChar_of_contractible.of_homeomorph hf.isEmbedding.toHomeomorph
  have hsub : range f ⊆ insert a A := range_subset_iff.2 fun v ↦ (hmem v).2
  have hI : HasEulerChar ↥(A ∩ range f) 2 := by
    let g : ↥(ball (0 : EuclideanSpace ℝ (Fin 3)) r \ {0}) → X := fun v ↦ f ⟨v, v.2.1⟩
    have hg : IsEmbedding g := hf.isEmbedding.comp (IsEmbedding.inclusion fun v hv ↦ hv.1)
    have hrange : range g = A ∩ range f := by
      refine Set.ext fun y ↦ ⟨?_, ?_⟩
      · rintro ⟨v, rfl⟩
        refine ⟨((hsub ⟨_, rfl⟩).resolve_left fun h' ↦ v.2.2 ?_), _, rfl⟩
        exact congrArg Subtype.val (hf.injective (h'.trans hf0.symm) :
          (⟨(v : EuclideanSpace ℝ (Fin 3)), v.2.1⟩ : ball (0 : EuclideanSpace ℝ (Fin 3)) r) = _)
      · rintro ⟨hy, v, rfl⟩
        exact ⟨⟨v, v.2, fun h0 ↦ haA (hf0 ▸ (Subtype.ext h0 : v = ⟨0, mem_ball_self hr⟩) ▸ hy)⟩,
          rfl⟩
    exact (hasEulerChar_spaceSphere.of_homotopyEquiv
      (puncturedBallHomotopyEquiv hr).symm).of_homeomorph
        (hg.toHomeomorph.trans (Homeomorph.setCongr hrange))
  have := (HasEulerChar.of_cover_subset (A := insert a A) hA hf.isOpen_range
    (inter_eq_left.2 (subset_insert a A)).symm (inter_eq_left.2 hsub).symm
    (insert_subset (Or.inr ⟨_, hf0⟩) subset_union_left) hI).1 h hB
  rwa [show χ + 1 - 2 = χ - 1 by ring] at this

/-- Putting back finitely many interior points of a 3-manifold lowers the Euler characteristic by
their number. -/
theorem HasEulerChar.union_finset [T1Space X] {A : Set X} (P : Finset X)
    (hP : ∀ a ∈ P, a ∈ manifoldInterior 3 X ∧ a ∉ A)
    (hopen : ∀ Q ⊆ P, IsOpen (A ∪ (Q : Set X))) {χ : ℤ} (h : HasEulerChar A χ) :
    HasEulerChar ↥(A ∪ (P : Set X)) (χ - P.card) := by
  classical
  induction P using Finset.induction with
  | empty => simpa using h.of_homeomorph (Homeomorph.setCongr (by simp : A = A ∪ ↑(∅ : Finset X)))
  | @insert a P ha ih =>
    have hins : insert a (A ∪ (P : Set X)) = A ∪ ↑(insert a P) := by
      rw [Finset.coe_insert, union_insert]
    have hstep := HasEulerChar.insert_point (hopen P (Finset.subset_insert a P))
      (hP a (Finset.mem_insert_self a P)).1
      (fun h' ↦ h'.elim (hP a (Finset.mem_insert_self a P)).2 ha)
      (hins ▸ hopen _ subset_rfl)
      (ih (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))
        fun Q hQ ↦ hopen Q (hQ.trans (Finset.subset_insert a P)))
    rw [Finset.card_insert_of_notMem ha, Nat.cast_succ, ← sub_sub]
    exact hstep.of_homeomorph (Homeomorph.setCongr hins)

/-- The classes of an involution without fixed points are half as many as the points. -/
theorem two_mul_natCard_quot_of_involutive {α : Type} [Finite α] (f : α → α) (hf : ∀ a, f (f a) = a)
    (hne : ∀ a, f a ≠ a) : 2 * Nat.card (Quot fun a b ↦ b = f a) = Nat.card α := by
  classical
  let Q := Quot fun a b ↦ b = f a
  have : Fintype α := Fintype.ofFinite α
  have : Finite Q := Finite.of_surjective (Quot.mk _) Quot.mk_surjective
  have : Fintype Q := Fintype.ofFinite Q
  have hgen : ∀ {a b : α}, Relation.EqvGen (fun a b ↦ b = f a) a b → b = a ∨ b = f a :=
    fun {a b} h ↦ by
      induction h with
      | rel a b h => exact Or.inr h
      | refl a => exact Or.inl rfl
      | symm a b _ ih =>
        rcases ih with rfl | rfl
        exacts [Or.inl rfl, Or.inr (hf a).symm]
      | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hf a)]
  have hrel : ∀ {a b : α}, (Quot.mk _ a : Q) = Quot.mk _ b → b = a ∨ b = f a := fun h ↦
    hgen (Quot.eqvGen_exact h)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ (α := α),
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Finset.univ : Finset Q))
      (f := Quot.mk _) fun a _ ↦ Finset.mem_univ _]
  rw [Finset.sum_congr rfl (g := fun _ ↦ 2) fun q _ ↦ ?_, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]
  induction q using Quot.ind with
  | _ a =>
    rw [show (Finset.univ.filter fun b ↦ (Quot.mk _ b : Q) = Quot.mk _ a) = {a, f a} from ?_,
      Finset.card_pair (hne a).symm]
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ hrel h.symm, ?_⟩
    rintro (rfl | rfl)
    exacts [rfl, (Quot.sound (r := fun a b ↦ b = f a) rfl).symm]

namespace TetrahedralGluing

variable {T : TetrahedralGluing}

/-- Flags with a set of all four vertices are not glued. -/
theorem card_topFlagClass_of_four_mem {ks : Finset ℕ} (h4 : 4 ∈ ks) :
    Nat.card (T.TopFlagClass ks) = Fintype.card T.Tetrahedron * Nat.card (TopFlag ks) := by
  have hno : ∀ a b, ¬ T.TopFlagRel ks a b := fun a b ⟨i, hi, _⟩ ↦ hi ⟨4, h4⟩ (by
    rw [Finset.eq_univ_of_card _ ((a.2.1 ⟨4, h4⟩).2.trans (Fintype.card_fin 4).symm)]
    exact Finset.mem_univ i)
  rw [← Nat.card_eq_fintype_card, ← Nat.card_prod]
  exact Nat.card_congr ⟨Quot.lift id fun a b h ↦ (hno a b h).elim, Quot.mk _,
    Quot.ind fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Flags with a set of three vertices and no larger one are glued in pairs. -/
theorem two_mul_card_topFlagClass {ks : Finset ℕ} (h3 : 3 ∈ ks) (hle : ∀ k ∈ ks, k ≤ 3) :
    2 * Nat.card (T.TopFlagClass ks) = Fintype.card T.Tetrahedron * Nat.card (TopFlag ks) := by
  classical
  have hex : ∀ F : TopFlag ks, ∃ i : Fin 4, ∀ v, v ∈ (F.1 ⟨3, h3⟩).1 ↔ v ≠ i := fun F ↦ by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show (F.1 ⟨3, h3⟩).1ᶜ.card = 1 by
      rw [Finset.card_compl, (F.1 ⟨3, h3⟩).2]; rfl)
    refine ⟨i, fun v ↦ ?_⟩
    simpa using (Finset.ext_iff.1 hi v).not
  choose i hi using hex
  let f : T.Tetrahedron × TopFlag ks → T.Tetrahedron × TopFlag ks := fun a ↦
    ((T.partner (a.1, i a.2)).1, a.2.map (T.vertexMap (a.1, i a.2)))
  have hnot : ∀ (F : TopFlag ks) k, i F ∉ (F.1 k).1 := fun F k h ↦
    (hi F _).1 (F.2 k ⟨3, h3⟩ (hle k k.2) h) rfl
  have huniq : ∀ (F : TopFlag ks) v, v ∉ (F.1 ⟨3, h3⟩).1 → v = i F := fun F v hv ↦
    not_not.1 (mt (hi F v).2 hv)
  have hmap : ∀ a : T.Tetrahedron × TopFlag ks,
      i (f a).2 = (T.partner (a.1, i a.2)).2 := fun a ↦ by
    rw [← T.vertexMap_opposite]
    refine (huniq _ _ ?_).symm
    simpa [f, TopFlag.map] using hnot a.2 ⟨3, h3⟩
  have hff : ∀ a, f (f a) = a := fun a ↦ by
    have hp : ((f a).1, i (f a).2) = T.partner (a.1, i a.2) := Prod.ext rfl (hmap a)
    show ((T.partner ((f a).1, i (f a).2)).1, (f a).2.map (T.vertexMap ((f a).1, i (f a).2))) = a
    rw [hp, T.partner_partner, T.vertexMap_partner]
    refine Prod.ext rfl (Subtype.ext (funext fun k ↦ Subtype.ext ?_))
    simp [f, TopFlag.map, Finset.map_map]
  have hne : ∀ a, f a ≠ a := fun a h ↦ T.partner_ne (a.1, i a.2) (Prod.ext
    (congrArg Prod.fst h : (f a).1 = a.1) ((hmap a).symm.trans (by rw [h])))
  rw [← Nat.card_eq_fintype_card, ← Nat.card_prod, ← two_mul_natCard_quot_of_involutive f hff hne]
  refine congrArg (2 * ·) (Nat.card_congr (Quot.congrRight fun a b ↦ ⟨?_, fun hb ↦
    ⟨i a.2, hnot a.2, hb⟩⟩))
  rintro ⟨v, hv, rfl⟩
  rw [huniq a.2 v (hv _)]

/-- The two-element sets of vertices up to gluing are the edges. -/
theorem card_topFlagClass_two : Nat.card (T.TopFlagClass {2}) = Nat.card T.Edge := by
  classical
  let k₀ : ({2} : Finset ℕ) := ⟨2, by simp⟩
  have : Unique ({2} : Finset ℕ) :=
    ⟨⟨k₀⟩, fun k ↦ Subtype.ext (Finset.mem_singleton.1 k.2)⟩
  let g : LocalEdge → TopFlag {2} := fun z ↦ ⟨fun k ↦ ⟨z.1.toFinset, by
    rw [Sym2.card_toFinset, if_neg z.2, show (k : ℕ) = 2 from Finset.mem_singleton.1 k.2]⟩,
    fun _ _ _ ↦ subset_rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨fun z w h ↦ Subtype.ext (Sym2.ext fun v ↦ ?_), fun F ↦ ?_⟩
    · have := congrArg (fun F : TopFlag {2} ↦ v ∈ (F.1 k₀).1) h
      simpa [g] using this
    · obtain ⟨a, b, hab, hF⟩ := Finset.card_eq_two.1 (F.1 k₀).2
      refine ⟨⟨s(a, b), by simpa using hab⟩, Subtype.ext (funext fun k ↦ Subtype.ext ?_)⟩
      rw [Unique.eq_default k,
        show (default : ({2} : Finset ℕ)) = k₀ from (Unique.eq_default _).symm, hF]
      ext v
      simp [g]
  refine (Nat.card_congr (Quot.congr ((Equiv.refl T.Tetrahedron).prodCongr
    (Equiv.ofBijective g hg)) fun a b ↦ ?_)).symm
  have key : ∀ v, g b.2 = (g a.2).map v ↔ b.2.1 = a.2.1.map v := fun v ↦ by
    constructor
    · intro h
      refine Sym2.ext fun w ↦ ?_
      obtain ⟨u, rfl⟩ := v.surjective w
      have := congrArg (fun F : TopFlag {2} ↦ v u ∈ (F.1 k₀).1) h
      simpa [g, TopFlag.map, Sym2.mem_map] using this
    · intro h
      refine Subtype.ext (funext fun k ↦ Subtype.ext ?_)
      ext w
      obtain ⟨u, rfl⟩ := v.surjective w
      simp [g, TopFlag.map, h, Sym2.mem_map]
  constructor
  · rintro ⟨i, hi, hb, he⟩
    exact ⟨i, fun k ↦ by simpa [g] using hi, Prod.ext hb ((key _).2 he)⟩
  · rintro ⟨i, hi, hb⟩
    obtain ⟨hb, he⟩ := Prod.ext_iff.1 hb
    exact ⟨i, by simpa [g] using hi k₀, hb, (key _).1 he⟩

/-- The points where a set of two, three or four vertices is on top have Euler characteristic the
number of edges less that of tetrahedra. -/
theorem hasEulerChar_topRegions :
    HasEulerChar ↥(T.topRegion {2} ∪ T.topRegion {3} ∪ T.topRegion {4})
      ((Nat.card T.Edge : ℤ) - Fintype.card T.Tetrahedron) := by
  have region : ∀ ks : Finset ℕ, ks.Nonempty → (∀ k ∈ ks, 2 ≤ k) →
      HasEulerChar ↥(T.topRegion ks) (Nat.card (T.TopFlagClass ks)) := fun ks h0 hks ↦
    have := h0.to_subtype
    hasEulerChar_topRegion hks
  set t := Fintype.card T.Tetrahedron
  have c3 : 2 * Nat.card (T.TopFlagClass {3}) = t * 4 := by
    rw [two_mul_card_topFlagClass (by simp) (by simp),
      show Nat.card (TopFlag {3}) = 4 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  have c23 : 2 * Nat.card (T.TopFlagClass ({2} ∪ {3})) = t * 12 := by
    rw [two_mul_card_topFlagClass (by simp) (by simp),
      show Nat.card (TopFlag ({2} ∪ {3})) = 12 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  have c4 : Nat.card (T.TopFlagClass {4}) = t * 1 := by
    rw [card_topFlagClass_of_four_mem (by simp),
      show Nat.card (TopFlag {4}) = 1 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  have c24 : Nat.card (T.TopFlagClass ({2} ∪ {4})) = t * 6 := by
    rw [card_topFlagClass_of_four_mem (by simp),
      show Nat.card (TopFlag ({2} ∪ {4})) = 6 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  have c34 : Nat.card (T.TopFlagClass ({3} ∪ {4})) = t * 4 := by
    rw [card_topFlagClass_of_four_mem (by simp),
      show Nat.card (TopFlag ({3} ∪ {4})) = 4 by rw [Nat.card_eq_fintype_card]; decide +kernel]
  have c234 : Nat.card (T.TopFlagClass (({2} ∪ {4}) ∪ ({3} ∪ {4}))) = t * 12 := by
    rw [card_topFlagClass_of_four_mem (by simp),
      show Nat.card (TopFlag (({2} ∪ {4}) ∪ ({3} ∪ {4}))) = 12 by
        rw [Nat.card_eq_fintype_card]; decide +kernel]
  have union : ∀ {U V : Set T.GluedSpace}, IsOpen U → IsOpen V → ∀ {a b c : ℤ},
      HasEulerChar U a → HasEulerChar V b → HasEulerChar ↥(U ∩ V) c →
        HasEulerChar ↥(U ∪ V) (a + b - c) := fun {U V} hU hV {a b c} ha hb hc ↦
    (HasEulerChar.of_cover_subset (A := U ∪ V) hU hV (inter_eq_left.2 subset_union_left).symm
      (inter_eq_left.2 subset_union_right).symm subset_rfl hc).1 ha hb
  have h23 := union (isOpen_topRegion {2}) (isOpen_topRegion {3})
    (region {2} (by simp) (by simp)) (region {3} (by simp) (by simp))
    ((region ({2} ∪ {3}) (by simp) (by simp)).of_homeomorph
      (Homeomorph.setCongr (topRegion_inter _ _).symm))
  have h2434 := union (isOpen_topRegion ({2} ∪ {4})) (isOpen_topRegion ({3} ∪ {4}))
    (region _ (by simp) (by simp)) (region _ (by simp) (by simp))
    ((region (({2} ∪ {4}) ∪ ({3} ∪ {4})) (by simp) (by simp)).of_homeomorph
      (Homeomorph.setCongr (topRegion_inter _ _).symm))
  have h := union ((isOpen_topRegion {2}).union (isOpen_topRegion {3})) (isOpen_topRegion {4})
    h23 (region {4} (by simp) (by simp)) (h2434.of_homeomorph (Homeomorph.setCongr (by
      rw [union_inter_distrib_right, topRegion_inter, topRegion_inter])))
  convert h using 1
  rw [card_topFlagClass_two, c4, c24, c34, c234]
  push_cast
  omega

/-- A point off the truncation triangles with no coordinate one has a set of two, three or four
vertices on top: those of its positive coordinates. -/
theorem IsInner.exists_inRegion {p : T.TruncatedPieces} (hp : IsInner p) :
    InRegion {2} p ∨ InRegion {3} p ∨ InRegion {4} p := by
  classical
  set x := (p.1.2 : Fin 4 → ℝ)
  set A := Finset.univ.filter fun v ↦ 0 < x v
  have htop : IsTopSet A x := ⟨fun a ha b hb ↦
    (not_lt.1 (by simpa [A] using hb)).trans_lt (by simpa [A] using ha),
    fun a ha ↦ by simpa [A] using ha⟩
  have hsum : ∑ v ∈ A, x v = 1 := by
    rw [Finset.sum_filter, ← p.1.2.2.2]
    exact Finset.sum_congr rfl fun v _ ↦ by
      split_ifs with hv
      exacts [rfl, le_antisymm (p.1.2.2.1 v) (not_lt.1 hv)]
  have h2 : 2 ≤ A.card := by
    by_contra h
    obtain h | h : A.card = 0 ∨ A.card = 1 := by omega
    · simp [Finset.card_eq_zero.1 h] at hsum
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
      rw [hv, Finset.sum_singleton] at hsum
      exact (hp v).1.ne hsum
  have h4 : A.card ≤ 4 := A.card_le_univ.trans_eq (Fintype.card_fin 4)
  obtain h | h | h : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  exacts [Or.inl ⟨hp, fun k hk ↦ ⟨A, (Finset.mem_singleton.1 hk).symm ▸ h, htop⟩⟩,
    Or.inr (Or.inl ⟨hp, fun k hk ↦ ⟨A, (Finset.mem_singleton.1 hk).symm ▸ h, htop⟩⟩),
    Or.inr (Or.inr ⟨hp, fun k hk ↦ ⟨A, (Finset.mem_singleton.1 hk).symm ▸ h, htop⟩⟩)]

/-- The point of a corner which is not truncated. -/
def cornerPoint (a : {a : T.Tetrahedron × Fin 4 // ¬ T.IsIdealCorner a.1 a.2}) :
    T.TruncatedPieces :=
  ⟨⟨a.1.1, Pi.single a.1.2 1, single_mem_stdSimplex ℝ a.1.2⟩, fun v hv ↦ by
    show (Pi.single a.1.2 1 : Fin 4 → ℝ) v ≤ 2 / 3
    rw [Pi.single_eq_of_ne fun h ↦ a.2 (by rwa [h] at hv)]
    norm_num⟩

/-- The interior vertices are distinct points, and they are the points off the truncation
triangles outside the regions. -/
theorem exists_vertexPoint (T : TetrahedralGluing) :
    ∃ P : T.InteriorVertex → T.GluedSpace, Function.Injective P ∧
      range P = (T.truncationTriangles ∪
        (T.topRegion {2} ∪ T.topRegion {3} ∪ T.topRegion {4}))ᶜ := by
  classical
  -- the vertex at which a point is
  let atV : T.TruncatedPieces → Option T.Vertex := fun p ↦
    if h : ∃ v, (p.1.2 : Fin 4 → ℝ) v = 1 then some (T.vertex p.1.1 h.choose) else none
  have hone : ∀ (p : T.TruncatedPieces) {v w : Fin 4}, (p.1.2 : Fin 4 → ℝ) v = 1 →
      0 < (p.1.2 : Fin 4 → ℝ) w → w = v := fun p v w hv hw ↦ by
    by_contra hne
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {w, v})
      fun i _ _ ↦ p.1.2.2.1 i
    rw [Finset.sum_pair hne, p.1.2.2.2] at this
    change (p.1.2 : Fin 4 → ℝ) w + (p.1.2 : Fin 4 → ℝ) v ≤ 1 at this
    linarith
  have hatV : ∀ (p : T.TruncatedPieces) v, (p.1.2 : Fin 4 → ℝ) v = 1 →
      atV p = some (T.vertex p.1.1 v) := fun p v hv ↦ by
    have h : ∃ v, (p.1.2 : Fin 4 → ℝ) v = 1 := ⟨v, hv⟩
    simp only [atV, dif_pos h, Option.some.injEq]
    exact congrArg (fun w ↦ T.vertex p.1.1 w)
      (hone p hv (lt_of_lt_of_eq one_pos h.choose_spec.symm))
  have hrel : ∀ p q, T.PointRel p q → atV p = atV q := fun p q hpq ↦ by
    obtain ⟨i, hi, hq, hv⟩ := hpq
    by_cases h : ∃ v, (p.1.2 : Fin 4 → ℝ) v = 1
    · obtain ⟨v, hv1⟩ := h
      rw [hatV p v hv1, hatV q _ ((hv v).trans hv1)]
      refine congrArg some (Quot.sound ⟨i, fun hiv ↦ ?_, Prod.ext hq rfl⟩)
      rw [show v = i from hiv.symm, hi] at hv1
      exact zero_ne_one hv1
    · have h' : ¬ ∃ v, (q.1.2 : Fin 4 → ℝ) v = 1 := fun ⟨w, hw⟩ ↦ by
        obtain ⟨v, rfl⟩ := (T.vertexMap (p.1.1, i)).surjective w
        exact h ⟨v, (hv v).symm.trans hw⟩
      simp only [atV, dif_neg h, dif_neg h']
  have hcorner : ∀ x : T.InteriorVertex,
      ∃ a : {a : T.Tetrahedron × Fin 4 // ¬ T.IsIdealCorner a.1 a.2}, T.vertex a.1.1 a.1.2 = x.1 :=
    fun x ↦ by
      obtain ⟨⟨t, v⟩, h⟩ := Quot.exists_rep x.1
      exact ⟨⟨(t, v), fun hc ↦ x.2 (h ▸ (T.isIdeal_vertex_iff t v).2 hc)⟩, h⟩
  choose c hc using hcorner
  -- at a vertex the glued point depends on the vertex alone
  have hglue : ∀ {a b : T.Tetrahedron × Fin 4}, Relation.EqvGen T.VertexRel a b →
      ∀ ha hb, Quot.mk T.PointRel (cornerPoint ⟨a, ha⟩) = Quot.mk _ (cornerPoint ⟨b, hb⟩) :=
    fun {a b} hab ↦ by
      induction hab with
      | rel a b h =>
        intro ha hb
        obtain ⟨i, hi, rfl⟩ := h
        refine Quot.sound ⟨i, Pi.single_eq_of_ne hi _, rfl, fun v ↦ ?_⟩
        show (Pi.single (T.vertexMap (a.1, i) a.2) 1 : Fin 4 → ℝ) (T.vertexMap (a.1, i) v) =
          (Pi.single a.2 1 : Fin 4 → ℝ) v
        simp [Pi.single_apply]
      | refl => exact fun _ _ ↦ rfl
      | symm a b _ ih => exact fun ha hb ↦ (ih hb ha).symm
      | trans a b c h₁ _ ih₁ ih₂ =>
        intro ha hc
        have hb : ¬ T.IsIdealCorner b.1 b.2 := fun hb ↦ ha (by
          rw [← T.isIdeal_vertex_iff] at hb ⊢
          rwa [show T.vertex a.1 a.2 = T.vertex b.1 b.2 from Quot.eqvGen_sound h₁])
        exact (ih₁ ha hb).trans (ih₂ hb hc)
  refine ⟨fun x ↦ Quot.mk _ (cornerPoint (c x)), fun x y h ↦ Subtype.ext ?_, ?_⟩
  · have := congrArg (Quot.lift atV hrel) h
    rw [← hc x, ← hc y]
    exact Option.some_inj.1 ((hatV _ _ (Pi.single_eq_same _ _)).symm.trans
      (this.trans (hatV _ _ (Pi.single_eq_same _ _))))
  ext y
  constructor
  · rintro ⟨x, rfl⟩ (hyT | (h | h) | h)
    · obtain ⟨p, hp, v, hv, h23⟩ := hyT
      have hx : atV p = some x.1 := by
        rw [show atV p = atV (cornerPoint (c x)) from congrArg (Quot.lift atV hrel) hp,
          hatV _ _ (Pi.single_eq_same _ _)]
        exact congrArg some (hc x)
      by_cases h : ∃ w, (p.1.2 : Fin 4 → ℝ) w = 1
      · obtain ⟨w, hw⟩ := h
        have := hone p hw (h23 ▸ by norm_num : 0 < (p.1.2 : Fin 4 → ℝ) v)
        rw [this, hw] at h23
        norm_num at h23
      · simp [atV, dif_neg h] at hx
    all_goals exact (h.1 (c x).1.2).1.ne (Pi.single_eq_same _ _)
  · intro hy
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    have hnin : ¬ IsInner p := fun hp ↦ by
      rcases hp.exists_inRegion with h | h | h
      exacts [hy (Or.inr (Or.inl (Or.inl h))), hy (Or.inr (Or.inl (Or.inr h))),
        hy (Or.inr (Or.inr h))]
    simp only [IsInner, not_forall, not_and_or, not_lt, exists_prop] at hnin
    obtain ⟨v, hv | ⟨hc', hv⟩⟩ := hnin
    · have hv1 : (p.1.2 : Fin 4 → ℝ) v = 1 := le_antisymm (p.1.2.2.2 ▸
        Finset.single_le_sum (fun i _ ↦ p.1.2.2.1 i) (Finset.mem_univ v)) hv
      have hni : ¬ T.IsIdealCorner p.1.1 v := fun h ↦ by
        have := p.2 v h
        rw [hv1] at this
        norm_num at this
      let x : T.InteriorVertex := ⟨T.vertex p.1.1 v, fun h ↦ hni ((T.isIdeal_vertex_iff _ _).1 h)⟩
      have hx : Relation.EqvGen T.VertexRel (c x).1 (p.1.1, v) := Quot.eqvGen_exact (hc x)
      refine ⟨x, (hglue hx (c x).2 hni).trans (congrArg (Quot.mk _) ?_)⟩
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun w ↦ ?_))))
      show (Pi.single v 1 : Fin 4 → ℝ) w = (p.1.2 : Fin 4 → ℝ) w
      by_cases hw : w = v
      · rw [hw, Pi.single_eq_same, hv1]
      · rw [Pi.single_eq_of_ne hw]
        exact le_antisymm (p.1.2.2.1 w) (not_lt.1 fun h ↦ hw (hone p hv1 h))
    · exact (hy (Or.inl ⟨p, rfl, v, hc', le_antisymm (p.2 v hc') hv⟩)).elim

end TetrahedralGluing

namespace GluedTriangulation

open TetrahedralGluing

variable {M : Type} [TopologicalSpace M]

/-- The Euler characteristic of a triangulated compact 3-manifold is the number of edges less
those of interior vertices and tetrahedra. -/
theorem eulerCharacteristic_eq (T : GluedTriangulation M) :
    eulerCharacteristic M =
      (Nat.card T.Edge : ℤ) - T.numInteriorVertices - Fintype.card T.Tetrahedron := by
  classical
  let G := T.toTetrahedralGluing
  obtain ⟨e, hM, hb⟩ : {e : G.GluedSpace ≃ₜ M // IsTopologicalManifoldWithBoundary 3 M ∧
      e '' G.truncationTriangles = manifoldBoundary 3 M} := T.boundaryHomeomorph
  have := hM.t2Space
  have := G.compactSpace_gluedSpace
  have : CompactSpace M := e.compactSpace
  set R := G.topRegion {2} ∪ G.topRegion {3} ∪ G.topRegion {4}
  obtain ⟨P, hP, hPR⟩ := exists_vertexPoint G
  have hint : e ⁻¹' manifoldInterior 3 M = R ∪ range P := by
    have hbd : e ⁻¹' manifoldBoundary 3 M = G.truncationTriangles := by
      rw [← hb, preimage_image_eq _ e.injective]
    have hdisj : Disjoint R G.truncationTriangles := disjoint_left.2 fun y hR hy ↦ by
      obtain ⟨p, rfl, v, hv, h23⟩ := hy
      have : IsInner p := by rcases hR with (h | h) | h <;> exact h.1
      exact ((this v).2 hv).ne h23
    rw [show manifoldInterior 3 M = (manifoldBoundary 3 M)ᶜ from (compl_compl _).symm,
      preimage_compl, hbd, hPR]
    ext y
    simp only [mem_compl_iff, mem_union]
    exact ⟨fun hy ↦ (em (y ∈ R)).imp_right fun hR ↦ fun h ↦ h.elim hy hR,
      fun h hy ↦ h.elim (fun hR ↦ disjoint_left.1 hdisj hR hy) fun hn ↦ hn (Or.inl hy)⟩
  have hdisjP : Disjoint R (range P) := hPR ▸ disjoint_compl_right.mono_right
    (compl_subset_compl.2 subset_union_right)
  have hRo : IsOpen R :=
    ((isOpen_topRegion _).union (isOpen_topRegion _)).union (isOpen_topRegion _)
  have : Fintype G.InteriorVertex := Fintype.ofFinite _
  have hFi : HasEulerChar ↥(e '' R ∪ ↑(Finset.univ.image (e ∘ P)))
      (((Nat.card G.Edge : ℤ) - Fintype.card G.Tetrahedron) -
        ((Finset.univ.image (e ∘ P)).card : ℕ)) := by
    refine HasEulerChar.union_finset _ (fun a ha ↦ ?_) (fun Q hQ ↦ ?_)
      (hasEulerChar_topRegions.of_homeomorph (e.image R))
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      refine ⟨(hint.symm ▸ Or.inr ⟨x, rfl⟩ : P x ∈ e ⁻¹' manifoldInterior 3 M), fun h ↦ ?_⟩
      exact disjoint_left.1 hdisjP (e.injective.mem_set_image.1 h) ⟨x, rfl⟩
    · -- the interior less finitely many points is open
      have hi : e '' R ∪ (Q : Set M) = manifoldInterior 3 M \
          ↑(Finset.univ.image (e ∘ P) \ Q) := by
        ext y
        obtain ⟨z, rfl⟩ := e.surjective y
        have hz : e z ∈ manifoldInterior 3 M ↔ z ∈ R ∪ range P := Set.ext_iff.1 hint z
        simp only [mem_union, e.injective.mem_set_image, mem_sdiff, hz, Finset.coe_sdiff,
          Finset.coe_image, Finset.coe_univ, image_univ, range_comp]
        refine ⟨fun h ↦ h.elim (fun hR ↦ ⟨Or.inl hR, fun h' ↦
          disjoint_left.1 hdisjP hR h'.1⟩) fun hq ↦
          ⟨Or.inr ?_, fun h' ↦ h'.2 hq⟩, fun ⟨h, hn⟩ ↦ h.imp_right fun hp ↦ ?_⟩
        · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (hQ hq)
          exact ⟨x, e.injective hx⟩
        · by_contra hq
          exact hn ⟨hp, hq⟩
      rw [hi]
      exact isOpen_manifoldInterior.sdiff (Finset.finite_toSet _).isClosed
  have hcard : (Finset.univ.image (e ∘ P)).card = Nat.card G.InteriorVertex := by
    rw [Finset.card_image_of_injective _ (e.injective.comp hP), Nat.card_eq_fintype_card,
      Finset.card_univ]
  have hset : e '' R ∪ ↑(Finset.univ.image (e ∘ P)) = manifoldInterior 3 M := by
    rw [Finset.coe_image, Finset.coe_univ, image_univ, range_comp, ← image_union, ← hint,
      image_preimage_eq _ e.surjective]
  -- the manifold pushes into its interior
  obtain ⟨F, hF0, -, hFW, hF1⟩ :=
    hM.exists_push_into_interior isOpen_univ isCompact_univ subset_rfl
  let pushed : C(M, manifoldInterior 3 M) :=
    ⟨fun x ↦ ⟨F (1, x), hF1 x trivial⟩, (F.continuous.comp (by fun_prop)).subtype_mk _⟩
  let eq : ContinuousMap.HomotopyEquiv (manifoldInterior 3 M) M :=
    { toFun := ⟨Subtype.val, continuous_subtype_val⟩
      invFun := pushed
      left_inv := ⟨(ContinuousMap.Homotopy.symm
        { toFun := fun q ↦ ⟨F (q.1, q.2.1), hFW q.1 q.2.1 q.2.2⟩
          continuous_toFun := (F.continuous.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun q ↦ Subtype.ext (hF0 q.1)
          map_one_left := fun q ↦ rfl })⟩
      right_inv := ⟨(ContinuousMap.Homotopy.symm
        { toContinuousMap := F
          map_zero_left := hF0
          map_one_left := fun q ↦ rfl })⟩ }
  rw [((hFi.of_homeomorph (Homeomorph.setCongr hset)).of_homotopyEquiv
    eq).eulerCharacteristic_eq, hcard, numInteriorVertices]
  ring

end GluedTriangulation

end Canon
