/-
String nets on the annulus whose legs all run out of it.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Out
import Canon.Lemmas.Links5.Proofs.StringNet.Annulus.Reorder
import Canon.Lemmas.Links5.Proofs.StringNet.LegEquiv
import Canon.Lemmas.Published5.StringNet.CollarExamples

/-!
# String nets on the annulus whose legs all run out of it

The legs of the graphs with outward legs are those of a boundary value on the parametrised boundary
circles of the annulus, up to their order and up to what they are inside the annulus. So the
string-net space of these graphs is one of topological graphs.

## Main results

* `Links5.StringNet.exists_outEquiv`: the isomorphism with the topological space.
* `Links5.StringNet.exists_openOut`: the graphs with outward legs are topological ones.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open Published5.StringNet
open scoped Manifold

noncomputable section

namespace Links5.StringNet

universe w s v u

/-! ### Boundary values with the same legs near the boundary -/

section Legs

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' K : Set S}
  {V : LegFamily C U} {V' : LegFamily C U'}

/-- Boundary values with the same legs near the boundary have the same graphs. -/
theorem exists_changeLegs (hU : U = U') (hKU : K ⊆ U) (hK : IsCompact K)
    (h : (Published5.StringNet.strands V.1).AgreeOutside (Published5.StringNet.strands V'.1) K)
    (Γ : GraphWithLegs σ U V) :
    ∃ Γ' : GraphWithLegs σ U' V', Γ'.toGraphData = Γ.toGraphData := by
  subst hU
  obtain ⟨K', hKU', hK', h'⟩ := Γ.agree
  exact ⟨⟨Γ.toColouredGraph, K' ∪ K, union_subset hKU' hKU, hK'.union hK, AgreeOutside.trans
    (agreeOutside_mono subset_union_left h') (agreeOutside_mono subset_union_right h)⟩, rfl⟩

/-- **Boundary values with the same legs near the boundary** have the same string nets. -/
theorem exists_legsEquiv (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] (hU : U = U')
    (hKU : K ⊆ U) (hK : IsCompact K)
    (h : (Published5.StringNet.strands V.1).AgreeOutside (Published5.StringNet.strands V'.1) K) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k] SpaceWithLegs k σ U' V', ∀ Γ Γ',
      Γ'.toGraphData = Γ.toGraphData → e (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  subst hU
  have key : ∀ {V V' : LegFamily C U}, (Published5.StringNet.strands V.1).AgreeOutside
      (Published5.StringNet.strands V'.1) K → ∃ f : SpaceWithLegs k σ U V →ₗ[k]
        SpaceWithLegs k σ U V', ∀ Γ Γ', Γ'.toGraphData = Γ.toGraphData →
          f (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := fun {V V'} h => by
    choose F hF using exists_changeLegs (σ := σ) (V := V) (V' := V') rfl hKU hK h
    refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k fun Γ => SpaceWithLegs.mk k (F Γ))
      (Submodule.span_le.2 fun c hc => ?_), fun Γ Γ' hΓ => ?_⟩
    · obtain ⟨n, x, Γ, M, d, y, hd, hy, ha, h0, rfl⟩ := hc
      simpa [map_sum] using SpaceWithLegs.sum_smul_mk k hd (fun i => (hF (Γ i)).symm ▸ hy i)
        (fun i j => by rw [hF, hF]; exact ha i j) h0
    · refine (Submodule.liftQ_apply _ _ _).trans ?_
      rw [Finsupp.linearCombination_single, one_smul,
        GraphWithLegs.ext_toGraphData ((hF Γ).trans hΓ.symm)]
  obtain ⟨f, hf⟩ := key h
  obtain ⟨g, hg⟩ := key ⟨h.2, h.1⟩
  refine ⟨.ofLinearMap f g (SpaceWithLegs.hom_ext fun Γ => ?_)
    (SpaceWithLegs.hom_ext fun Γ => ?_), hf⟩
  · obtain ⟨Γ', hΓ⟩ := exists_changeLegs (V' := V) rfl hKU hK ⟨h.2, h.1⟩ Γ
    simp [hg Γ Γ' hΓ, hf Γ' Γ hΓ.symm]
  · obtain ⟨Γ', hΓ⟩ := exists_changeLegs (V' := V') rfl hKU hK h Γ
    simp [hf Γ Γ' hΓ, hg Γ' Γ hΓ.symm]

end Legs

/-! ### The legs of the annulus -/

section Listed

variable {C : Type u}

/-- Coloured points of the circle can be listed. -/
theorem exists_circleValue {n : ℕ} {a : Fin n → AddCircle (1 : ℝ)} (ha : Function.Injective a)
    (c : Fin n → C) : ∃ (V : CircleValue C) (e : Fin n ≃ Fin V.points.length),
      ∀ i, (V.points[e i].1 : AddCircle (1 : ℝ)) = a i ∧ V.points[e i].2 = c i := by
  have h : ∀ i, ∃ x ∈ Ico (0 : ℝ) 1, (x : AddCircle (1 : ℝ)) = a i := fun i => by
    simpa using (AddCircle.coe_image_Ico_eq (p := (1 : ℝ)) 0).superset (mem_univ (a i))
  choose x hx hxa using h
  have hi : Function.Injective x := fun i j h => ha (by rw [← hxa, ← hxa, h])
  refine ⟨⟨.ofFn fun i => (x (Tuple.sort x i), c (Tuple.sort x i)),
    List.pairwise_ofFn.2 fun i j hij => ((Tuple.monotone_sort x).strictMono_of_injective
      (hi.comp (Tuple.sort x).injective)) hij, fun y hy => ?_⟩,
    (Tuple.sort x).symm.trans (finCongr (List.length_ofFn).symm), fun i => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact hx _
  · simp [hxa]

/-- The listed points of the circle are distinct. -/
theorem injective_coe_points (V : CircleValue C) :
    Function.Injective fun i : Fin V.points.length => (V.points[i].1 : AddCircle (1 : ℝ)) := by
  intro i j h
  have key : ∀ i j : Fin V.points.length, i < j → V.points[i].1 ≠ V.points[j].1 := fun i j hij =>
    (List.pairwise_iff_getElem.1 V.pairwise i j i.2 j.2 hij).ne
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := 0) (p := (1 : ℝ))
    (by simpa using V.mem _ (List.getElem_mem i.2))
      (by simpa using V.mem _ (List.getElem_mem j.2))).1 h
  rcases lt_trichotomy i j with hij | hij | hij
  exacts [(key i j hij h).elim, hij, (key j i hij h.symm).elim]

end Listed

/-- The times of outward legs as those of the legs on the collars of the annulus. -/
def legTime : ℝ ≃o ℝ :=
  minIso (OrderIso.refl ℝ) (affineIso (α := 4) four_pos (-(3 / 5)))

theorem legTime_apply (t : ℝ) : legTime t = min t (4 * t + -(3 / 5)) :=
  rfl

/-- At these times the legs on the collars have the heights of the outward legs. -/
theorem squash_legTime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    squash (1 / 4 + legTime t * (-1 - 1 / 4)) = 1 / 4 + t * (-1 - 1 / 4) := by
  rw [legTime_apply]
  rcases le_total t (1 / 5) with h | h
  · rw [min_eq_right (by linarith), squash_of_mem (m := 0)
      ⟨by norm_num; linarith, by norm_num; linarith [ht.1]⟩]
    norm_num
    ring
  · rw [min_eq_left (by linarith), squash_of_nonpos (by linarith)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The outward legs are legs on the collars of the annulus, at other times. -/
theorem exists_collarLegs (V W : CircleValue C) : ∃ W' : Bool → CircleValue C,
    (∀ p ∈ outLegs V W, ∃ q ∈ annulusCollars.legs W',
      q.2 = p.2 ∧ EqOn (q.1 ∘ legTime) p.1 (Icc 0 1)) ∧
    ∀ q ∈ annulusCollars.legs W', ∃ p ∈ outLegs V W,
      q.2 = p.2 ∧ EqOn (q.1 ∘ legTime) p.1 (Icc 0 1) := by
  obtain ⟨V', e, he⟩ := exists_circleValue (C := C) (neg_injective.comp (injective_coe_points V))
    fun i => (V.points[i].2ᘁ : C)
  have hlow : ∀ x : ℝ × C,
      EqOn ((annulusCollars.map false ∘ (vertical (1 / 4) (-1) x).1) ∘ legTime)
        (vertical (1 / 4) (-1) x).1 (Icc 0 1) := fun x t ht => by
    refine (congrArg squashMap (proj_lineMap _ _ _ _)).trans
      (Eq.trans ?_ (proj_lineMap _ _ _ _).symm)
    exact Prod.ext rfl (squash_legTime ht)
  have hup : ∀ i : Fin V.points.length,
      EqOn ((annulusCollars.map true ∘ (vertical (1 / 4) (-1) V'.points[e i]).1) ∘ legTime)
        (vertical (3 / 4) 2 (V.points[i].1, (V.points[i].2ᘁ : C))).1 (Icc 0 1) := fun i t ht => by
    refine (congrArg (halfTurn ∘ squashMap) (proj_lineMap _ _ _ _)).trans
      (Eq.trans ?_ (proj_lineMap _ _ _ _).symm)
    exact Prod.ext (neg_eq_iff_eq_neg.2 (he i).1) ((congrArg (1 - ·) (squash_legTime ht)).trans
      (show 1 - (1 / 4 + t * (-1 - 1 / 4)) = 3 / 4 + t * (2 - 3 / 4) by ring))
  refine ⟨fun b => cond b V' W, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x hx => ?_,
    List.forall_mem_map.2 fun x hx => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, List.mem_flatMap.2 ⟨true, by simp, List.mem_map_of_mem (List.getElem_mem _)⟩,
      (he ⟨i, hi⟩).2, hup ⟨i, hi⟩⟩
  · exact ⟨_, List.mem_flatMap.2 ⟨false, by simp, List.mem_map_of_mem hx⟩, rfl, hlow x⟩
  · obtain ⟨_ | _, -, hq⟩ := List.mem_flatMap.1 hq <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hx), rfl, hlow x⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      obtain rfl : j = e i := congrArg Fin.val hi.symm
      exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem i.2)), (he i).2,
        hup i⟩

variable {V W : CircleValue C}

/-- The start of an outward leg lies inside the annulus. -/
theorem height_outLegs {p : (ℝ → Cylinder) × C} (hp : p ∈ outLegs V W) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ 3 / 20) : (p.1 t).2 ∈ Icc (1 / 16 : ℝ) (15 / 16) := by
  rcases List.mem_append.1 hp with h | h <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 h <;>
    refine mem_of_eq_of_mem (lineMap_im _ _ _) ⟨?_, ?_⟩ <;> norm_num <;> linarith

variable [Preadditive C]

/-- Outside a compact part of the annulus the outward legs are the legs on the collars. -/
theorem outLegs_agreeOutside {W' : Bool → CircleValue C}
    (h : ∀ p ∈ outLegs V W, ∃ q ∈ annulusCollars.legs W',
      q.2 = p.2 ∧ EqOn (q.1 ∘ legTime) p.1 (Icc 0 1))
    (h' : ∀ q ∈ annulusCollars.legs W', ∃ p ∈ outLegs V W,
      q.2 = p.2 ∧ EqOn (q.1 ∘ legTime) p.1 (Icc 0 1)) :
    (Published5.StringNet.strands (outLegs V W)).AgreeOutside
      (Published5.StringNet.strands (annulusCollars.legs W'))
      {x | x.2 ∈ Icc (1 / 16 : ℝ) (15 / 16)} := by
  have h0 : legTime (3 / 20) = 0 := by rw [legTime_apply]; norm_num
  have h1 : legTime 1 = 1 := by rw [legTime_apply]; norm_num
  refine ⟨strands_occursOutside_of_eqOn fun p hp a b ha hab hb hn => ?_,
    strands_occursOutside_of_eqOn fun q hq a b ha hab hb hn => ?_⟩
  · obtain ⟨q, hq, hc, he⟩ := h p hp
    have h3 : 3 / 20 < a := not_le.1 fun h => hn a ⟨le_rfl, hab⟩ (height_outLegs hp ha h)
    exact ⟨q, hq, hc, legTime, he, h0 ▸ legTime.monotone h3.le, h1 ▸ legTime.monotone hb,
      fun h => by linarith, fun _ => h1⟩
  · obtain ⟨p, hp, hc, he⟩ := h' q hq
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, legTime.symm t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨legTime.le_symm_apply.2 (((legTime.monotone (by norm_num)).trans_eq h0).trans ht.1),
        legTime.symm_apply_le.2 (ht.2.trans_eq h1.symm)⟩
    have he' : ∀ t ∈ Icc (0 : ℝ) 1, p.1 (legTime.symm t) = q.1 t := fun t ht => by
      simpa using (he (hI t ht)).symm
    refine ⟨p, hp, hc.symm, legTime.symm, he', (hI a ⟨ha, hab.trans hb⟩).1,
      (hI b ⟨ha.trans hab, hb⟩).2, ?_, fun _ => legTime.symm_apply_eq.2 h1.symm⟩
    rintro rfl
    refine (hn 0 ⟨le_rfl, hab⟩ ?_).elim
    rw [← he' 0 ⟨le_rfl, zero_le_one⟩, legTime.symm_apply_eq.2 h0.symm]
    exact height_outLegs hp (by norm_num) le_rfl

attribute [local instance] PivotalCategoryB.toOther

/-- The annulus with its outward legs without their ends. -/
def openCollar : Set Cylinder :=
  {x | x.2 ∈ Ioo (-1 : ℝ) 2}

/-- It is the complement of the parts of the collars below the ends of their legs. -/
theorem openCollar_eq : openCollar = (⋃ a, annulusCollars.map a '' {x | x.2 ≤ -1})ᶜ := by
  have h1 : squashMap '' {x | x.2 ≤ -1} = {x | x.2 ≤ -1} := by
    refine (image_congr fun (x : Cylinder) (hx : x.2 ≤ -1) => ?_).trans (image_id _)
    exact Prod.ext rfl (squash_of_nonpos (by linarith))
  have h2 : halfTurn '' {x | x.2 ≤ -1} = {x | 2 ≤ x.2} := by
    rw [image_eq_preimage_of_inverse halfTurn_halfTurn halfTurn_halfTurn]
    ext x
    change 1 - x.2 ≤ -1 ↔ 2 ≤ x.2
    constructor <;> intro h <;> linarith
  rw [← iSup_eq_iUnion, iSup_bool_eq]
  change _ = ((halfTurn ∘ squashMap) '' _ ∪ squashMap '' _)ᶜ
  rw [image_comp, h1, h2]
  ext x
  simp [openCollar, and_comm]

/-- The boundary values of the collars that have the outward legs. -/
theorem exists_collarValue (V W : CircleValue C) : ∃ W' : Bool → CircleValue C,
    (∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1}, IsCompact K ∧
      (Published5.StringNet.strands (outLegs V W)).AgreeOutside
        (Published5.StringNet.strands (annulusCollars.legs W')) K) ∧
    (∀ i, ∃ j, (endValue (annulusCollars.value W')).point j = (endValue (outValue V W)).point i ∧
      (endValue (annulusCollars.value W')).colour j = (endValue (outValue V W)).colour i) ∧
    ∀ j, ∃ i, (endValue (annulusCollars.value W')).point j = (endValue (outValue V W)).point i ∧
      (endValue (annulusCollars.value W')).colour j = (endValue (outValue V W)).colour i := by
  obtain ⟨W', h, h'⟩ := exists_collarLegs V W
  have h1 : legTime 1 = 1 := by rw [legTime_apply]; norm_num
  have hone : ∀ {p q : (ℝ → Cylinder) × C}, EqOn (q.1 ∘ legTime) p.1 (Icc 0 1) → q.1 1 = p.1 1 :=
    fun he => by simpa [h1] using he (right_mem_Icc.2 zero_le_one)
  refine ⟨W', ⟨_, fun x hx => ⟨?_, ?_⟩, isCompact_annulus _ _, outLegs_agreeOutside h h'⟩,
    fun i => ?_, fun j => ?_⟩
  · exact lt_of_lt_of_le (by norm_num) hx.1
  · exact lt_of_le_of_lt hx.2 (by norm_num)
  · obtain ⟨q, hq, hc, he⟩ := h _ (List.getElem_mem i.2)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    exact ⟨⟨j, hj⟩, hone he, hc⟩
  · obtain ⟨p, hp, hc, he⟩ := h' _ (List.getElem_mem j.2)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨i, hi⟩, hone he, hc⟩

/-- Every graph with outward legs is a topological one. -/
theorem exists_openOut {V W : CircleValue C} (Γ : OutGraph V W) :
    ∃ G : Canon.StringNet.ColouredGraph (topOrientation orientation) openCollar
      (endValue (outValue V W)), Γ.AgreeOutside (closeData G.toGraphData) ∅ := by
  obtain ⟨W', ⟨K, hKU, hK, ha⟩, h, h'⟩ := exists_collarValue V W
  obtain ⟨Γ₁, hΓ₁⟩ := exists_changeLegs (V' := annulusCollars.value W')
    interior_annulusCollars.symm hKU hK ha Γ
  obtain ⟨G₁, Γ₂, hG₁, h2⟩ := exists_open (isSqueeze_lift annulusCollars W') Γ₁
  rw [openCollar_eq]
  obtain ⟨G, hG⟩ := exists_reorder (fun j => (h' j).imp fun i hi => ⟨hi.1.symm, hi.2.symm⟩)
    (fun i => (h i).imp fun j hj => ⟨hj.1.symm, hj.2.symm⟩) G₁
  rw [hG₁, hΓ₁] at h2
  exact ⟨G, AgreeOutside.trans ⟨h2.2, h2.1⟩ hG⟩

/-- **The string nets with outward legs are topological ones.** -/
theorem exists_outEquiv [PivotalCategoryB C] (k : Type w) [Field k] [Linear k C]
    (hC : IsUnitCentral C) (V W : CircleValue C) :
    ∃ e : OutSpace k V W ≃ₗ[k] Canon.StringNet.Space k (topOrientation orientation) openCollar
        (endValue (outValue V W)),
      ∀ (Γ : OutGraph V W) G, Γ.AgreeOutside (closeData G.toGraphData) ∅ →
        e (SpaceWithLegs.mk k Γ) = Canon.StringNet.toSpace k _ _ (endValue (outValue V W)) G := by
  obtain ⟨W', ⟨K, hKU, hK, ha⟩, h, h'⟩ := exists_collarValue V W
  obtain ⟨e₁, h₁⟩ := exists_legsEquiv (σ := orientation) (V := outValue V W)
    (V' := annulusCollars.value W') k interior_annulusCollars.symm hKU hK ha
  obtain ⟨e₂, h₂⟩ := exists_equiv_collars (k := k) hC annulusCollars W'
  rw [openCollar_eq]
  obtain ⟨e₃, h₃⟩ := exists_reorderEquiv h h' k (o := topOrientation orientation)
    (R := (⋃ a, annulusCollars.map a '' {x | x.2 ≤ -1})ᶜ)
  refine ⟨e₁.trans (e₂.trans e₃.symm), fun Γ G hG => ?_⟩
  obtain ⟨Γ₁, hΓ₁⟩ := exists_changeLegs (V' := annulusCollars.value W')
    interior_annulusCollars.symm hKU hK ha Γ
  obtain ⟨G₁, hG₁⟩ := exists_reorder h h' G
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₁ Γ Γ₁ hΓ₁, LinearEquiv.symm_apply_eq,
    h₃ G G₁ hG₁]
  exact h₂ Γ₁ G₁ (hΓ₁ ▸ AgreeOutside.trans hG hG₁)

end Links5.StringNet

end
