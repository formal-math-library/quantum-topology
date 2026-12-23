/-
The spaces of the coupons of a coloured ribbon graph, counted.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Contraction
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.FusionWeight

/-!
# The coupon spaces of a ribbon graph, counted

Let the coupons of a ribbon graph have all their legs on their top bases and let the ribbons be
coloured by a list of objects that holds a dual of each of its members, the ribbons with free ends
in fixed colours.  The sum over the colourings of the product of the dimensions of the coupon
spaces is the count of the abstract graph of the coupons and the ribbons between them, with the
ribbons with free ends as external labels, times one factor for the colour of each annulus.

## Main definitions

* `SkeinStructure.GraphBasis.RibbonEdge`: the ribbons between coupons.
* `SkeinStructure.GraphBasis.couponAt`: the coupon of a base of such a ribbon.
* `SkeinStructure.GraphBasis.freeLabel`: the label that a free base gives to the row.

## Main results

* `SkeinStructure.GraphBasis.sum_prod_finrank_baseColour`
* `SkeinStructure.GraphBasis.sum_prod_finrank_baseColour_eq_genusWeight`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Module

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {Γ : RibbonGraphB}

/-- A ribbon between coupons: it is no annulus and has no free base. -/
abbrev RibbonEdge (Γ : RibbonGraphB) : Type :=
  {r : Fin Γ.ribbons // Γ.annular r = false ∧ ∀ x, ¬Γ.IsFree (r, x)}

/-- A base of a ribbon that is no annulus and is not free is a leg of a coupon. -/
theorem exists_mem_legs {b : Fin Γ.ribbons × Bool} (ha : Γ.annular b.1 = false)
    (hb : ¬Γ.IsFree b) : ∃ v top, b ∈ Γ.legs v top :=
  Classical.byContradiction fun h => hb ⟨ha, fun v top hm => h ⟨v, top, hm⟩⟩

/-- The coupon to which a base of a ribbon between coupons is attached. -/
def couponAt (e : RibbonEdge Γ) (x : Bool) : Fin Γ.coupons :=
  (exists_mem_legs (b := (e.1, x)) e.2.1 (e.2.2 x)).choose

/-- A base of a ribbon between coupons is on the top of its coupon. -/
theorem couponAt_mem (hbot : ∀ v, Γ.legs v false = []) (e : RibbonEdge Γ) (x : Bool) :
    (e.1, x) ∈ Γ.legs (couponAt e x) true := by
  obtain ⟨top, h⟩ := (exists_mem_legs (b := (e.1, x)) e.2.1 (e.2.2 x)).choose_spec
  cases top
  · rw [hbot] at h
    simp at h
  · exact h

/-- The coupon of a base is the one among whose legs on top it is. -/
theorem couponAt_eq_iff (hbot : ∀ v, Γ.legs v false = []) (e : RibbonEdge Γ) (x : Bool)
    (v : Fin Γ.coupons) : couponAt e x = v ↔ (e.1, x) ∈ Γ.legs v true := by
  refine ⟨fun h => h ▸ couponAt_mem hbot e x, fun h => ?_⟩
  by_contra hne
  exact Γ.legs_disjoint _ true v true (by simp [hne]) (couponAt_mem hbot e x) h

variable {ι : Type*} (dual : ι → ι)

/-- The label that a free base gives: the colour of the ribbon when the ribbon ends there, its
dual when it starts there. -/
def freeLabel (c : Fin Γ.ribbons → ι) (b : Fin Γ.ribbons × Bool) : ι :=
  if b.2 = Γ.dir b.1 then c b.1 else dual (c b.1)

open Classical in
/-- The labels that the ribbons with free bases give to the coupon `v`. -/
def freeLabelsAt (c : Fin Γ.ribbons → ι) (v : Fin Γ.coupons) : Multiset ι :=
  ∑ b, if Γ.IsFree b ∧ (b.1, !b.2) ∈ Γ.legs v true then {freeLabel dual c b} else 0

variable {dual}

section Weight

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Termwise isomorphic lists have isomorphic products. -/
theorem nonempty_tensorList_map_iso {α : Type*} (f g : α → C) :
    ∀ L : List α, (∀ a ∈ L, Nonempty (f a ≅ g a)) →
      Nonempty (tensorList (L.map f) ≅ tensorList (L.map g))
  | [], _ => ⟨Iso.refl _⟩
  | a :: L, h => by
    obtain ⟨e⟩ := h a (by simp)
    obtain ⟨e'⟩ := nonempty_tensorList_map_iso f g L fun b hb => h b (by simp [hb])
    exact ⟨tensorListCons _ _ ≪≫ whiskerRightIso e _ ≪≫ whiskerLeftIso _ e' ≪≫
      (tensorListCons _ _).symm⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  [RightRigidCategory C] [Fintype ι] {V : ι → C}

omit [Fintype ι] in
open Classical in
/-- The space of a coupon has the dimension of the weight of the labels of its legs. -/
theorem finrank_baseColour (hbot : ∀ v, Γ.legs v false = [])
    (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i))) (c : Fin Γ.ribbons → ι) (v : Fin Γ.coupons) :
    finrank k (Γ.baseColour (fun r => V (c r)) v false ⟶ Γ.baseColour (fun r => V (c r)) v true) =
      fusionWeight k V (freeLabelsAt dual c v +
        edgeLabels dual (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
          (fun e => couponAt e (Γ.dir e.1)) (fun e => c e.1) v) := by
  let lab : Fin Γ.ribbons × Bool → ι := fun b =>
    if b.2 = Γ.dir b.1 then dual (c b.1) else c b.1
  have hlab : (((Γ.legs v true).map lab : List ι) : Multiset ι) =
      freeLabelsAt dual c v + edgeLabels dual (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
        (fun e => couponAt e (Γ.dir e.1)) (fun e => c e.1) v := by
    have h1 : (((Γ.legs v true).map lab : List ι) : Multiset ι) =
        ∑ b, if b ∈ Γ.legs v true then {lab b} else 0 := by
      rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ Γ.legs v true) =
        (Γ.legs v true).toFinset by ext; simp, List.sum_toFinset _ (Γ.legs_nodup v true)]
      generalize Γ.legs v true = L
      induction L with
      | nil => rfl
      | cons a L ih => simp [← ih]
    rw [h1, freeLabelsAt, edgeLabels, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [couponAt_eq_iff hbot]
    rw [← Finset.sum_subtype (Finset.univ.filter fun r =>
        Γ.annular r = false ∧ ∀ x, ¬Γ.IsFree (r, x)) (fun r => by simp)
        (fun r => (if (r, !Γ.dir r) ∈ Γ.legs v true then ({c r} : Multiset ι) else 0) +
          if (r, Γ.dir r) ∈ Γ.legs v true then {dual (c r)} else 0),
      Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases ha : Γ.annular r = true
    · simp [RibbonGraphB.IsFree, ha, fun e => Γ.annular_not_leg r e v true ha]
    rw [Bool.not_eq_true] at ha
    have hleg : ∀ x, Γ.IsFree (r, x) → (r, x) ∉ Γ.legs v true := fun x hx => hx.2 v true
    rw [Fintype.sum_bool, Fintype.sum_bool]
    by_cases ht : Γ.IsFree (r, true) <;> by_cases hf : Γ.IsFree (r, false)
    · simp [ha, hleg, ht, hf]
    · cases hd : Γ.dir r <;> simp [ha, hleg, ht, hf, hd, lab, freeLabel]
    · cases hd : Γ.dir r <;> simp [ha, hleg, ht, hf, hd, lab, freeLabel]
    · cases hd : Γ.dir r <;> simp [ha, ht, hf, hd, lab, add_comm]
  obtain ⟨u⟩ := nonempty_tensorList_map_iso (Γ.legColour (fun r => V (c r)) (!true))
    (fun b => V (lab b)) (Γ.legs v true) fun b _ => by
    simp only [RibbonGraphB.legColour, RibbonGraphB.upward, lab, Bool.not_true]
    by_cases h : b.2 = Γ.dir b.1
    · simpa [h] using hdual (c b.1)
    · simp only [beq_eq_false_iff_ne.2 h, h]
      exact ⟨Iso.refl _⟩
  rw [← hlab, fusionWeight_coe, List.map_map]
  exact (Linear.homCongr k (eqToIso (by simp [RibbonGraphB.baseColour, hbot, tensorList]))
    u).finrank_eq

variable (Γ) (X : Fin Γ.ribbons → C)

open Classical in
/-- **The coupon spaces of a ribbon graph are counted by its abstract graph.** -/
theorem sum_prod_finrank_baseColour (hbot : ∀ v, Γ.legs v false = [])
    (hV : Function.Injective V) (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i)))
    (c₀ : Fin Γ.ribbons → ι) (hc₀ : ∀ b, Γ.IsFree b → V (c₀ b.1) = X b.1) :
    ∑ c : {c : Fin Γ.ribbons → ι // ∀ b, Γ.IsFree b → V (c b.1) = X b.1},
      ∏ v, finrank k
        (Γ.baseColour (fun r => V (c.1 r)) v false ⟶ Γ.baseColour (fun r => V (c.1 r)) v true) =
      Fintype.card ι ^ Fintype.card {r // Γ.annular r = true} *
        graphCount dual (fusionWeight k V) (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
          (fun e => couponAt e (Γ.dir e.1)) (freeLabelsAt dual c₀) := by
  have hcol : ∀ c : Fin Γ.ribbons → ι, (∀ b, Γ.IsFree b → V (c b.1) = X b.1) →
      ∀ b, Γ.IsFree b → c b.1 = c₀ b.1 := fun c h b hb => hV ((h b hb).trans (hc₀ b hb).symm)
  let ext : ({r // Γ.annular r = true} → ι) × (RibbonEdge Γ → ι) → Fin Γ.ribbons → ι :=
    fun q r => if ha : Γ.annular r = true then q.1 ⟨r, ha⟩
      else if he : ∀ x, ¬Γ.IsFree (r, x) then q.2 ⟨r, by simpa using ha, he⟩ else c₀ r
  let E : {c : Fin Γ.ribbons → ι // ∀ b, Γ.IsFree b → V (c b.1) = X b.1} ≃
      ({r // Γ.annular r = true} → ι) × (RibbonEdge Γ → ι) :=
    { toFun := fun c => (fun r => c.1 r.1, fun e => c.1 e.1)
      invFun := fun q => ⟨ext q, fun b hb => by
        rw [← hc₀ b hb]
        refine congrArg V ?_
        simp only [ext, hb.1, Bool.false_eq_true, dite_false]
        rw [dif_neg fun h => h b.2 hb]⟩
      left_inv := fun c => by
        refine Subtype.ext (funext fun r => ?_)
        simp only [ext]
        split_ifs with ha he
        · rfl
        · rfl
        · obtain ⟨x, hx⟩ := Classical.not_forall_not.1 he
          exact (hcol c.1 c.2 _ hx).symm
      right_inv := fun q => by
        refine Prod.ext (funext fun r => by simp [ext, r.2]) (funext fun e => ?_)
        simp [ext, e.2.1, e.2.2] }
  rw [Fintype.sum_equiv E (fun c => _) (fun q => ∏ v, fusionWeight k V (freeLabelsAt dual c₀ v +
      edgeLabels dual (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
        (fun e => couponAt e (Γ.dir e.1)) q.2 v)) fun c => ?_]
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, smul_eq_mul]
    rfl
  refine Finset.prod_congr rfl fun v _ => (finrank_baseColour hbot hdual c.1 v).trans ?_
  refine congrArg (fun A => fusionWeight k V (A + _)) (Finset.sum_congr rfl fun b _ => ?_)
  split_ifs with h
  · rw [freeLabel, freeLabel, hcol c.1 c.2 b h.1]
  · rfl

variable [MonoidalPreadditive C] [MonoidalLinear k C]

open Classical in
/-- **The count of a connected graph** of genus `g` without annuli, every ribbon of which meets a
coupon: the weight of the labels of its free bases in genus `g`. -/
theorem sum_prod_finrank_baseColour_eq_genusWeight (hbot : ∀ v, Γ.legs v false = [])
    (hV : Function.Injective V) (hdual : ∀ i, Nonempty ((V i)ᘁ ≅ V (dual i)))
    (hH : ∀ A B : C, finrank k (A ⟶ B) = ∑ i, finrank k (A ⟶ V i) * finrank k (V i ⟶ B))
    (c₀ : Fin Γ.ribbons → ι) (hc₀ : ∀ b, Γ.IsFree b → V (c₀ b.1) = X b.1)
    (hann : ∀ r, Γ.annular r = false) (hmeet : ∀ b, Γ.IsFree b → ¬Γ.IsFree (b.1, !b.2))
    {n g : ℕ} (hn : Γ.coupons = n + 1) (hg : Fintype.card (RibbonEdge Γ) = g + n)
    (hconn : IsConnectedGraph (fun e : RibbonEdge Γ => couponAt e (!Γ.dir e.1))
      (fun e => couponAt e (Γ.dir e.1))) :
    ∑ c : {c : Fin Γ.ribbons → ι // ∀ b, Γ.IsFree b → V (c b.1) = X b.1},
      ∏ v, finrank k
        (Γ.baseColour (fun r => V (c.1 r)) v false ⟶ Γ.baseColour (fun r => V (c.1 r)) v true) =
      genusWeight dual (fusionWeight k V) g
        (∑ b ∈ Finset.univ.filter Γ.IsFree, {freeLabel dual c₀ b}) := by
  have : IsEmpty {r // Γ.annular r = true} :=
    ⟨fun r => Bool.false_ne_true ((hann r.1).symm.trans r.2)⟩
  rw [sum_prod_finrank_baseColour Γ X hbot hV hdual c₀ hc₀,
    Fintype.card_eq_zero (α := {r // Γ.annular r = true}), pow_zero, one_mul,
    graphCount_eq_genusWeight (sum_fusionWeight_mul hH hdual) (by simpa using hn) _ _ _
      hconn hg]
  refine congrArg (genusWeight dual (fusionWeight k V) g) ?_
  simp only [freeLabelsAt]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : Γ.IsFree b
  · obtain ⟨v, top, hv⟩ := exists_mem_legs (b := (b.1, !b.2)) hb.1 (hmeet b hb)
    obtain rfl : top = true := by
      cases top
      · rw [hbot] at hv; simp at hv
      · rfl
    rw [Fintype.sum_eq_single v fun w hw => if_neg fun h =>
      Γ.legs_disjoint w true v true (by simp [hw]) h.2 hv]
    simp [hb, hv]
  · simp [hb]

end Weight

end SkeinStructure.GraphBasis

end
