/-
Rewriting planar webs into combinations of irreducible ones.
-/
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Lemmas.WebCategory.DiagEq
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Algebra.Order.Ring.Int

/-!
# Irreducible webs span

A set of local pictures, each equal modulo relations to a combination of webs with fewer vertices
or, for a loop, to a scalar, cuts out the irreducible webs: those that contain none of the
pictures after any isotopy.  Every web is then a combination of irreducible ones.  The rewriting
ends because two numbers are invariant under isotopy: the number of vertices, and a state sum
that doubles with every loop.

* `Skein.PlanarWebSignature.numVertices`: the number of vertices of a list of layers.
* `Skein.PlanarWebSignature.loopWeight`: the state sum.
* `Skein.PlanarWebSignature.mem_span_irreducible_sup_of_size`,
  `Skein.PlanarWebSignature.mem_span_irreducible_sup`: irreducible webs span.
* `Skein.PlanarWebCategory.span_eq_top_of_layerProd_mem`: from combinations modulo relations to
  morphisms.
-/

noncomputable section

universe u

open PresentedBicategory

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- One for a vertex, nothing for a cup or a cap. -/
def Piece.numVertices : S.Piece → ℕ
  | .vertex _ => 1
  | _ => 0

/-- The number of vertices of a list of layers. -/
def numVertices (d : List S.Layer) : ℕ :=
  (d.map fun x => x.2.1.numVertices).sum

/-- The vertices of a concatenation. -/
@[simp]
theorem numVertices_append (d e : List S.Layer) :
    numVertices (d ++ e) = numVertices d + numVertices e := by
  simp [numVertices]

/-- Strands beside a web add no vertex. -/
@[simp]
theorem numVertices_whiskLayers (l r : List S.Colour) (d : List S.Layer) :
    numVertices (whiskLayers l r d) = numVertices d := by
  simp [numVertices, whiskLayers, Function.comp_def]

/-- A move of isotopy keeps the vertices. -/
theorem IsotopyMove.numVertices_eq {s t : List S.Colour} {x y : List S.Layer}
    (h : S.IsotopyMove s t x y) : numVertices x = numVertices y := by
  cases h <;> simp [numVertices, Piece.numVertices, add_comm]

/-- Isotopic webs have the same number of vertices. -/
theorem Isotopic.numVertices_eq {s t : List S.Colour} {d d' : S.Web s t} (h : Isotopic d d') :
    numVertices d.1 = numVertices d'.1 := by
  induction h with
  | rel a b h =>
    obtain ⟨l, r, s', t', x, y, below, above, hm, -, -, -, -, e, e'⟩ := h
    simp [e, e', hm.numVertices_eq]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The local rule of the state sum that detects loops: an arc has equal labels at its two ends
and a vertex has the label `false` on all legs. -/
def loopRule : S.Piece → List Bool → (List Bool →₀ ℤ)
  | .cup _, _ => Finsupp.single [false, false] 1 + Finsupp.single [true, true] 1
  | .cap _, t => if t = [false, false] ∨ t = [true, true] then Finsupp.single [] 1 else 0
  | .vertex v, _ => Finsupp.single (List.replicate (S.legs v).length false) 1

variable (S) in
/-- The labels of strands for the loop detector. -/
def loopModel : StrandModel ℤ (Piece.dom (S := S)) Piece.cod Bool where
  ok _ _ := True
  loc := loopRule
  loc_mem g t _ := by
    have hmem : ∀ {x : List S.Colour} {s : List Bool}, x.length = s.length →
        List.Forall₂ (fun _ _ => True) x s := fun h =>
      List.forall₂_iff_zip.2 ⟨h, fun _ => trivial⟩
    rcases g with c | c | v
    · refine add_mem ?_ ?_ <;> exact Finsupp.single_mem_supported ℤ _ (hmem rfl)
    · simp only [loopRule]
      split_ifs
      · exact Finsupp.single_mem_supported ℤ _ (hmem rfl)
      · exact zero_mem _
    · exact Finsupp.single_mem_supported ℤ _ (hmem (by simp [Piece.cod]))

/-- A state of the loop detector has one label for every end. -/
theorem length_of_mem_states {x : List S.Colour} {s : List Bool}
    (h : s ∈ (S.loopModel).states x) : s.length = x.length :=
  StrandModel.length_eq _ h

/-- The state with the label `false` on every end. -/
theorem replicate_false_mem_states (x : List S.Colour) :
    List.replicate x.length false ∈ (S.loopModel).states x :=
  List.forall₂_iff_zip.2 ⟨by simp, fun _ => trivial⟩

/-- The operator of the moves of isotopy vanishes on states. -/
theorem stateOp_isotopyRelations {x y : List S.Colour} {ρ : S.Diagram ℤ}
    (hρ : ρ ∈ S.isotopyRelations ℤ x y)
    (hm : ρ ∈ webSpan ℤ x y) {s : List Bool} (hs : s ∈ (S.loopModel).states x) :
    stateOp (S.loopModel).loc ρ (Finsupp.single s 1) = 0 := by
  have hlen := length_of_mem_states hs
  obtain ⟨d, e, hmove, rfl⟩ := hρ
  cases hmove with
  | exchange a p b p' c =>
    refine StrandModel.stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (x := a ++ p.dom ++ b ++ p'.dom ++ c) (y := a ++ p.cod ++ b ++ p'.cod ++ c)
      _ ⟨a, p, b, p', c, ?_, ?_, ?_⟩ hs
    · simp [isDiag_cons_iff, isDiag_nil_iff, List.append_assoc]
    · simp [isDiag_cons_iff, isDiag_nil_iff, List.append_assoc]
    · simp [layerProd]
  | zigzagLeft c =>
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hlen
    cases e <;>
      simp [layerProd, stateOp_mul, stateOp_ι, labelOp_single, loopModel, loopRule,
        embed_single]
  | zigzagRight c =>
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.1 hlen
    cases e <;>
      simp [layerProd, stateOp_mul, stateOp_ι, labelOp_single, loopModel, loopRule,
        embed_single]
  | turn v c t hv =>
    obtain rfl := List.length_eq_zero_iff.1 hlen
    have hl : (S.legs (S.turn v)).length = t.length + 1 := by
      rw [S.legs_turn, List.length_rotate, hv]; rfl
    simp [layerProd, stateOp_mul, stateOp_ι, labelOp_single, loopModel, loopRule,
      embed_single, hv, hl, List.replicate_succ, sub_eq_zero]
    rw [← List.replicate_succ', List.replicate_succ]

/-- The state sum of a list of layers with `false` on all ends. -/
def loopWeight (s t : List S.Colour) (d : List S.Layer) : ℤ :=
  stateOp (S.loopModel).loc (layerProd ℤ d)
    (Finsupp.single (List.replicate s.length false) 1) (List.replicate t.length false)

/-- Isotopic webs have the same state sum. -/
theorem Isotopic.loopWeight_eq {s t : List S.Colour} {d d' : S.Web s t} (h : Isotopic d d') :
    loopWeight s t d.1 = loopWeight s t d'.1 := by
  induction h with
  | rel a b h =>
    have hrel := Hom₂.mk_eq_mk_iff.1 (PlanarWebCategory.homMk_eq_of_isotopyStep
      (K := ℤ) (rel := fun _ _ => ∅) (s := ⟨s⟩) (t := ⟨t⟩) h)
    have h0 := StrandModel.stateOp_eq_zero (S.loopModel) (fun _ x y ρ hρ hm u hu => by
      rcases hρ with hρ | hρ
      · exact stateOp_isotopyRelations hρ hm hu
      · exact absurd hρ (Set.notMem_empty ρ)) hrel
      (Finsupp.single_mem_supported ℤ (1 : ℤ) (replicate_false_mem_states s))
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    exact congrArg (fun f : List Bool →₀ ℤ => f (List.replicate t.length false)) h0
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The state sum of a web is positive. -/
theorem one_le_loopWeight {s t : List S.Colour} {d : List S.Layer} (hd : S.IsWeb s t d) :
    1 ≤ loopWeight s t d := by
  have hrule : ∀ (g : S.Piece) (a o : List Bool), 0 ≤ loopRule g a o := by
    intro g a o
    rcases g with c | c | v <;> simp only [loopRule] <;>
      (try split_ifs) <;> simp [Finsupp.single_apply] <;> (try split_ifs) <;> norm_num
  have hfalse : ∀ g : S.Piece, 1 ≤ loopRule g (List.replicate g.dom.length false)
      (List.replicate g.cod.length false) := by
    intro g
    rcases g with c | c | v <;> simp [loopRule, Piece.dom, Piece.cod]
  suffices key : ∀ (d : List S.Layer) (x : List S.Colour) (f : List Bool →₀ ℤ),
      S.IsWeb x t d → (∀ o, 0 ≤ f o) → 1 ≤ f (List.replicate x.length false) →
      1 ≤ stateOp (S.loopModel).loc (layerProd ℤ d) f (List.replicate t.length false) by
    refine key d s _ hd (fun o => ?_) (by simp)
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  intro d
  induction d with
  | nil =>
    intro x f hd _ hf
    obtain rfl : x = t := hd
    simpa [layerProd] using hf
  | cons l d ih =>
    intro x f hd hpos hf
    obtain ⟨-, -, rfl, htail⟩ := isDiag_cons_iff.1 hd
    rw [layerProd, List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, stateOp_ι]
    have hv : ∀ a o, 0 ≤ labelOp (S.loopModel).loc l.1.length l.2.2.length l.2.1
        (Finsupp.single a 1) o := by
      intro a o
      rw [labelOp_single]
      split_ifs
      · rw [embed, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply]
        refine Finset.sum_nonneg fun i _ => ?_
        simp only [Finsupp.single_apply]
        split_ifs
        · exact hrule _ _ _
        · rfl
      · rfl
    have hexp : ∀ o, labelOp (S.loopModel).loc l.1.length l.2.2.length l.2.1 f o =
        ∑ a ∈ f.support, f a * labelOp (S.loopModel).loc l.1.length l.2.2.length l.2.1
          (Finsupp.single a 1) o := by
      intro o
      conv_lhs => rw [← f.sum_single]
      simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    refine ih _ _ htail (fun o => ?_) ?_
    · rw [hexp]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (hpos a) (hv a o)
    · rw [hexp]
      have hmem : List.replicate (l.1 ++ l.2.1.dom ++ l.2.2).length false ∈ f.support :=
        Finsupp.mem_support_iff.2 (by omega)
      refine le_trans ?_ (Finset.single_le_sum
        (fun a _ => mul_nonneg (hpos a) (hv a _)) hmem)
      refine le_trans ?_ (le_mul_of_one_le_left (hv _ _) hf)
      have e : List.replicate (l.1 ++ l.2.1.dom ++ l.2.2).length false =
          List.replicate l.1.length false ++ List.replicate l.2.1.dom.length false ++
            List.replicate l.2.2.length false := by
        simp [List.replicate_append_replicate, Nat.add_assoc]
      have e' : List.replicate (l.1 ++ l.2.1.cod ++ l.2.2).length false =
          List.replicate l.1.length false ++ List.replicate l.2.1.cod.length false ++
            List.replicate l.2.2.length false := by
        simp [List.replicate_append_replicate, Nat.add_assoc]
      rw [e, e', labelOp_single_context _ _ (by simp) (by simp), embed, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_apply (fun a b h => by simpa using h)]
      exact hfalse _

/-- A loop doubles the state sum. -/
theorem loopWeight_loop {s t l r : List S.Colour} {c : S.Colour} {below above : List S.Layer}
    (hb : S.IsWeb s (l ++ [] ++ r) below) :
    loopWeight s t (below ++ whiskLayers l r [([], .cup c, []), ([], .cap c, [])] ++ above) =
      2 * loopWeight s t (below ++ above) := by
  have e : ∀ w ∈ Finsupp.supported ℤ ℤ ((S.loopModel).states (l ++ [] ++ r)),
      stateOp (S.loopModel).loc
        (layerProd ℤ (whiskLayers l r [([], .cup c, []), ([], .cap c, [])])) w = (2 : ℤ) • w := by
    intro w hw
    refine map_eq_of_forall_single _ ((2 : ℤ) • LinearMap.id) (fun u hu => ?_) hw
    obtain ⟨pre, m, post, rfl, hp, hm, hq⟩ := StrandModel.exists_context _ hu
    obtain rfl := List.length_eq_zero_iff.1 (length_of_mem_states hm)
    have h := LinearMap.congr_fun (stateOp_whisk_comp_embed (S.loopModel).loc l r
      (length_of_mem_states hp) (length_of_mem_states hq)
      (layerProd ℤ [([], Piece.cup c, []), ([], Piece.cap c, [])])) (Finsupp.single [] (1 : ℤ))
    rw [LinearMap.comp_apply, LinearMap.comp_apply, embed_single] at h
    rw [layerProd, whisk_prod] at h
    rw [whiskLayers, layerProd, h]
    simp [stateOp_mul, stateOp_ι, labelOp_single, loopModel, loopRule, embed_single, two_smul]
  rw [loopWeight, loopWeight]
  simp only [layerProd, List.map_append, List.prod_append, stateOp_mul, LinearMap.comp_apply]
  have hw : stateOp (S.loopModel).loc (layerProd ℤ below)
      (Finsupp.single (List.replicate s.length false) 1) ∈
        Finsupp.supported ℤ ℤ ((S.loopModel).states (l ++ [] ++ r)) :=
    StrandModel.stateOp_mem _ (prod_mem_cells hb)
      (Finsupp.single_mem_supported ℤ (1 : ℤ) (replicate_false_mem_states s))
  rw [← layerProd, ← layerProd, ← layerProd, e _ hw, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {K : Type u} [CommRing K] {A : Type u} [Ring A] [Algebra K A]

/-- **Irreducible webs span.**  Let `size` be a measure of webs that is additive and invariant under
isotopy, let `E` send webs to an algebra, multiplicatively and compatibly with strands beside them,
and let `Q` be submodules of relations that contain the moves of isotopy.  If every picture of a
family is, modulo relations, a combination of smaller webs, or is a loop and a scalar, then modulo
relations every web is a combination of webs that contain no picture of the family up to isotopy. -/
theorem mem_span_irreducible_sup_of_size (size : List S.Layer → ℕ)
    (size_append : ∀ x y, size (x ++ y) = size x + size y)
    (size_whisk : ∀ l r x, size (whiskLayers l r x) = size x)
    (size_iso : ∀ {s t} {d d' : S.Web s t}, Isotopic d d' → size d.1 = size d'.1)
    (E : List S.Layer → A)
    (W : List S.Colour → List S.Colour → A →ₗ[K] A)
    (Q : List S.Colour → List S.Colour → Submodule K A)
    (happend : ∀ x y, E (x ++ y) = E x * E y)
    (hwhisk : ∀ l r x, E (whiskLayers l r x) = W l r (E x))
    (hleft : ∀ {s t u x a}, S.IsWeb s t x → a ∈ Q t u → E x * a ∈ Q s u)
    (hright : ∀ {s t u x a}, a ∈ Q s t → S.IsWeb t u x → a * E x ∈ Q s u)
    (hW : ∀ {s t a} l r, a ∈ Q s t → W l r a ∈ Q (l ++ s ++ r) (l ++ t ++ r))
    (hiso : ∀ {s t} {d d' : S.Web s t}, IsotopyStep d d' → E d.1 - E d'.1 ∈ Q s t)
    (bad : ∀ {s t : List S.Colour}, S.Web s t → Prop)
    (hbad : ∀ {s t} (w : S.Web s t), bad w →
      (∃ (c : S.Colour) (a : K), s = [] ∧ t = [] ∧ w.1 = [([], .cup c, []), ([], .cap c, [])] ∧
          E w.1 - a • E [] ∈ Q s t) ∨
        E w.1 ∈ Submodule.span K ((fun x : S.Web s t => E x.1) ''
          {x | size x.1 < size w.1}) ⊔ Q s t)
    {s t : List S.Colour} (d : S.Web s t) :
    E d.1 ∈ Submodule.span K ((fun x : S.Web s t => E x.1) ''
      {x | ∀ (x' : S.Web s t) (s' t' : List S.Colour) (w : S.Web s' t'),
        Isotopic x' x → bad w → ¬Contains x' w}) ⊔ Q s t := by
  set good := Submodule.span K ((fun x : S.Web s t => E x.1) ''
      {x | ∀ (x' : S.Web s t) (s' t' : List S.Colour) (w : S.Web s' t'),
        Isotopic x' x → bad w → ¬Contains x' w}) ⊔ Q s t
  suffices key : ∀ (n m : ℕ) (x : S.Web s t), size x.1 = n →
      (loopWeight s t x.1).natAbs = m → E x.1 ∈ good from key _ _ d rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro x hn hm
  by_cases hx : ∀ (x' : S.Web s t) (s' t' : List S.Colour) (w : S.Web s' t'),
      Isotopic x' x → bad w → ¬Contains x' w
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, rfl⟩)
  push Not at hx
  obtain ⟨x', s', t', w, hx', hw, l, r, below, above, x₁, hb, ha, e₁, h₁⟩ := hx
  have hiso' : Isotopic x x₁ := Relation.EqvGen.trans _ _ _ (.symm _ _ hx') h₁
  have hQ : E x.1 - E x₁.1 ∈ Q s t := by
    clear hn hm e₁ h₁ hx'
    induction hiso' with
    | rel a b h => exact hiso h
    | refl a => rw [sub_self]; exact zero_mem _
    | symm a b _ ih => rw [← neg_sub]; exact neg_mem ih
    | trans a b c _ _ ih₁ ih₂ => rw [← sub_add_sub_cancel (E a.1) (E b.1)]; exact add_mem ih₁ ih₂
  let ctx : A →ₗ[K] A :=
    (LinearMap.mulLeft K (E below)).comp ((LinearMap.mulRight K (E above)).comp (W l r))
  have hctx : ∀ y, ctx (E y) = E (below ++ whiskLayers l r y ++ above) := fun y => by
    simp [ctx, happend, hwhisk]
  have hweb : ∀ {y}, S.IsWeb s' t' y → S.IsWeb s t (below ++ whiskLayers l r y ++ above) :=
    fun hy => (hb.append (hy.whisk l r)).append ha
  have hctxQ : ∀ {a}, a ∈ Q s' t' → ctx a ∈ Q s t := fun h => hleft hb (hright (hW l r h) ha)
  suffices hmain : E x₁.1 ∈ good by
    have h := add_mem (Submodule.mem_sup_right hQ : E x.1 - E x₁.1 ∈ good) hmain
    rwa [sub_add_cancel] at h
  rw [e₁, ← hctx]
  have hcount : n = size below + size w.1 + size above := by
    rw [← hn, size_iso hiso', e₁, size_append, size_append, size_whisk]
  rcases hbad w hw with ⟨c, a, rfl, rfl, ew, h⟩ | h
  · have hE : ctx (E w.1) - a • ctx (E []) ∈ good := by
      rw [← map_smul, ← map_sub]
      exact Submodule.mem_sup_right (hctxQ h)
    have hnil : ctx (E []) ∈ good := by
      rw [hctx]
      have hy : S.IsWeb s t (below ++ whiskLayers l r [] ++ above) := hweb rfl
      have hs : size (below ++ whiskLayers l r [] ++ above) = size below + size above := by
        have := size_append [] []
        rw [size_append, size_append, size_whisk]
        simpa using this
      obtain hlt | hlt := (Nat.eq_zero_or_pos (size w.1)).symm
      · exact ihn _ (by simp only [hs]; omega) _ ⟨_, hy⟩ rfl rfl
      refine ihm _ ?_ ⟨_, hy⟩ (by simp only [hs]; omega) rfl
      · have h2 := loopWeight_loop (t := t) (c := c) (above := above) hb
        have h1 : 1 ≤ loopWeight s t (below ++ above) := by
          simpa [whiskLayers] using one_le_loopWeight hy
        have h3 : loopWeight s t x.1 = 2 * loopWeight s t (below ++ above) := by
          rw [hiso'.loopWeight_eq, e₁, ew, h2]
        have e0 : below ++ whiskLayers l r [] ++ above = below ++ above := by simp [whiskLayers]
        show (loopWeight s t _).natAbs < m
        simp only [← hm, h3, Int.natAbs_mul, e0, show Int.natAbs 2 = 2 from rfl]
        omega
    have h4 := add_mem hE (Submodule.smul_mem _ a hnil)
    rwa [sub_add_cancel] at h4
  · have hle : (Submodule.span K ((fun y : S.Web s' t' => E y.1) ''
        {y | size y.1 < size w.1}) ⊔ Q s' t') ≤ good.comap ctx := by
      refine sup_le (Submodule.span_le.2 ?_) fun a ha' => Submodule.mem_sup_right (hctxQ ha')
      rintro _ ⟨y, hy, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, hctx]
      refine ihn _ ?_ _ ⟨_, hweb y.2⟩ rfl rfl
      simp only [Set.mem_ofPred_eq] at hy
      simp only [size_append, size_whisk]
      omega
    exact hle h

/-- Irreducible webs span when every picture is, modulo relations, a combination of webs with fewer
vertices, or is a loop and a scalar. -/
theorem mem_span_irreducible_sup (E : List S.Layer → A)
    (W : List S.Colour → List S.Colour → A →ₗ[K] A)
    (Q : List S.Colour → List S.Colour → Submodule K A)
    (happend : ∀ x y, E (x ++ y) = E x * E y)
    (hwhisk : ∀ l r x, E (whiskLayers l r x) = W l r (E x))
    (hleft : ∀ {s t u x a}, S.IsWeb s t x → a ∈ Q t u → E x * a ∈ Q s u)
    (hright : ∀ {s t u x a}, a ∈ Q s t → S.IsWeb t u x → a * E x ∈ Q s u)
    (hW : ∀ {s t a} l r, a ∈ Q s t → W l r a ∈ Q (l ++ s ++ r) (l ++ t ++ r))
    (hiso : ∀ {s t} {d d' : S.Web s t}, IsotopyStep d d' → E d.1 - E d'.1 ∈ Q s t)
    (bad : ∀ {s t : List S.Colour}, S.Web s t → Prop)
    (hbad : ∀ {s t} (w : S.Web s t), bad w →
      (∃ (c : S.Colour) (a : K), s = [] ∧ t = [] ∧ w.1 = [([], .cup c, []), ([], .cap c, [])] ∧
          E w.1 - a • E [] ∈ Q s t) ∨
        E w.1 ∈ Submodule.span K ((fun x : S.Web s t => E x.1) ''
          {x | numVertices x.1 < numVertices w.1}) ⊔ Q s t)
    {s t : List S.Colour} (d : S.Web s t) :
    E d.1 ∈ Submodule.span K ((fun x : S.Web s t => E x.1) ''
      {x | ∀ (x' : S.Web s t) (s' t' : List S.Colour) (w : S.Web s' t'),
        Isotopic x' x → bad w → ¬Contains x' w}) ⊔ Q s t :=
  mem_span_irreducible_sup_of_size numVertices numVertices_append numVertices_whiskLayers
    Isotopic.numVertices_eq E W Q happend hwhisk hleft hright hW hiso bad hbad d

end Skein.PlanarWebSignature

namespace Skein.PlanarWebCategory

open PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}

/-- A family of combinations of webs that with the relations contains every web spans the
morphisms. -/
theorem span_eq_top_of_layerProd_mem {s t : List S.Colour} {ι : Type*} (f : ι → S.Diagram K)
    (hf : ∀ i, f i ∈ webSpan K s t)
    (h : ∀ d : S.Web s t,
      layerProd K d.1 ∈ Submodule.span K (Set.range f) ⊔ relSpan rel s t) :
    Submodule.span K (Set.range fun i =>
      (homMk (f i) (hf i) : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => ?_
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk φ
  have hsup : m ∈ Submodule.span K (Set.range f) ⊔ relSpan rel s t := by
    refine (Submodule.span_le.2 ?_) hm
    rintro _ ⟨d, hd, rfl⟩
    exact h ⟨d, hd⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hsup
  have ha' : a ∈ webSpan K s t :=
    (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hf i)) ha
  have e : Hom₂.mk (allRelations rel) (a + b) hm = Hom₂.mk (allRelations rel) a ha' :=
    Hom₂.mk_eq_mk_iff.2 (by rw [add_sub_cancel_left]; exact hb)
  rw [e]
  suffices key : ∀ x ∈ Submodule.span K (Set.range f), ∀ hx : x ∈ webSpan K s t,
      (Hom₂.mk (allRelations rel) x hx : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) ∈
        Submodule.span K (Set.range fun i =>
          (homMk (f i) (hf i) : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)) from key a ha ha'
  have hle : Submodule.span K (Set.range f) ≤ webSpan K s t :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hf i)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact fun _ => Submodule.subset_span ⟨i, rfl⟩
  | zero =>
    intro h0
    convert Submodule.zero_mem _
    exact Hom₂.mk_congr (R := allRelations rel) (hm' := zero_mem _) rfl
  | add x y hx hy ihx ihy =>
    intro hxy
    exact Submodule.add_mem _ (ihx (hle hx)) (ihy (hle hy))
  | smul c x hx ihx =>
    intro hcx
    exact Submodule.smul_mem _ c (ihx (hle hx))

end Skein.PlanarWebCategory
