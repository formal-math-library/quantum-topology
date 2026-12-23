import Canon.Other.Proofs.Lemmas.Algebra.HomogeneousMaps
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerRepresentation
import Canon.Other.Proofs.QuantumGroup.RootDatum
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Gradings on the functors of a tower

In a graded tower the dot and the crossings of added strands are homogeneous of the degrees of
the quiver Hecke algebra. Restriction keeps degrees. Coinduction of colour `i` from the weight `x`
is shifted by `d i * (⟨h i, x⟩ - 1)`, so that unit and counit get the degrees of a 2-Kac–Moody
algebra. Both keep the finitely generated modules of a block graded and finitely generated.

## Main definitions

* `Canon.TwoKacMoody.Tower.Grading`: a graded tower.
* `Canon.TwoKacMoody.Tower.IsGradedModule`: the modules that the gradings act on.
* `Canon.TwoKacMoody.Tower.Grading.stepPiece`: the pieces of `E i M` and `F i M`.

## Main statements

* `Canon.TwoKacMoody.Tower.Grading.isGradedModule_step`: the functors keep these modules.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower

open SignedIndex

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} {R : RootDatum D X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} (T : Tower k B R.toGeneralized Q Y)

/-- A grading of a tower: pieces of `B` that multiply, in which adding strands keeps degrees and
dots and crossings have the degrees of the quiver Hecke algebra. Every block is spanned by the
pieces and becomes a finitely generated module when a strand is added. -/
structure Grading where
  /-- The elements of each degree. -/
  piece : ℤ → Submodule k B
  mul_mem : ∀ {a b : ℤ} {p q : B}, p ∈ piece a → q ∈ piece b → p * q ∈ piece (a + b)
  iSupIndep_piece : iSupIndep piece
  one_mem : 1 ∈ piece 0
  shift_mem : ∀ i {a : ℤ} {p : B}, p ∈ piece a → T.shift i p ∈ piece a
  block_mem : ∀ y, T.block y ∈ piece 0
  dot_mem : ∀ i, T.dot i ∈ piece (D.dot i i)
  cross_mem : ∀ i j, T.cross i j ∈ piece (-D.dot i j)
  block_mul_mem : ∀ y b, T.block y * b ∈ ⨆ a, piece a
  shift_block_mul_mem : ∀ i y b, T.shift i (T.block y) * b ∈ ⨆ a, piece a
  fg_shift_block : ∀ i y, (LinearMap.range (LinearMap.mulLeft k (T.shift i (T.block y)))).FG

/-- The pieces `P` make `M` a graded module, finitely generated over `k` and of weight `x`. -/
structure IsGradedModule {T : Tower k B R.toGeneralized Q Y} (G : T.Grading) (x : X)
    (M : ModuleCat.{v} B) (P : ℤ → Submodule k M) : Prop where
  hasWeight : T.HasWeight M x
  finite : Module.Finite k M
  iSup_eq_top : iSup P = ⊤
  indep : iSupIndep P
  smul_mem : ∀ {a p : ℤ} {b : B} {m : M}, b ∈ G.piece a → m ∈ P p → b • m ∈ P (a + p)

namespace Grading

variable {T} (G : T.Grading) {i : I} {x : X} {M N : ModuleCat.{v} B}

/-- Evaluation of coinduced maps. -/
def coindVal (i : I) (M : ModuleCat.{v} B) :
    ((T.coind i).obj M : ModuleCat.{v} B) →ₗ[k] (B →ₗ[k] M) where
  toFun f := (f : T.coindSubgroup i M).1
  map_add' _ _ := rfl
  map_smul' r f := LinearMap.ext fun b => by
    show (f : T.coindSubgroup i M).1 (b * algebraMap k B r) = r • (f : T.coindSubgroup i M).1 b
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]

lemma coindVal_injective : Function.Injective (coindVal (T := T) i M) := fun _ _ h => Subtype.ext h

lemma resVal_injective : Function.Injective (resVal (T := T) i M) := fun _ _ h => Subtype.ext h

/-- The projection of `M` to the fixed part. -/
def resProj (i : I) (M : ModuleCat.{v} B) : M →ₗ[k] ((T.res i).obj M : ModuleCat.{v} B) where
  toFun m := (⟨T.e i • m, show T.e i • T.e i • m = _ by rw [smul_smul, e_mul_e]⟩ :
    T.resSubgroup i M)
  map_add' m n := resVal_injective (smul_add (T.e i) m n)
  map_smul' r m := resVal_injective (by
    show T.e i • algebraMap k B r • m = T.shift i (algebraMap k B r) • T.e i • m
    rw [T.shift_algebraMap, smul_smul, smul_smul, smul_mul_assoc, e_mul_e, ← Algebra.commutes,
      Algebra.smul_def])

/-- The linear maps `B → M` of degree `p`. -/
def homPiece (P : ℤ → Submodule k M) (p : ℤ) : Submodule k (B →ₗ[k] M) :=
  ⨅ a, ⨅ b ∈ G.piece a, (P (p + a)).comap (LinearMap.applyₗ b)

lemma mem_homPiece {P : ℤ → Submodule k M} {p : ℤ} {f : B →ₗ[k] M} :
    f ∈ G.homPiece P p ↔ ∀ a, ∀ b ∈ G.piece a, f b ∈ P (p + a) := by
  simp [homPiece, Submodule.mem_iInf]

/-- The shift of coinduction of colour `i` from the weight `x`. -/
def coindShift (R : RootDatum D X) (i : I) (x : X) : ℤ := D.d i * (R.coroot i x - 1)

/-- The pieces of the image of a graded module of weight `x` under the functor of a signed
colour. -/
def stepPiece : ∀ (s : SignedIndex I) (_ : X), (ℤ → Submodule k M) →
    ℤ → Submodule k ((T.action.G s).obj M : ModuleCat.{v} B)
  | .pos i, _, P, p => (P p).comap (resVal i M)
  | .neg i, x, P, p => (G.homPiece P (p - coindShift R i x)).comap (coindVal i M)

lemma mem_stepPiece_pos {P : ℤ → Submodule k M} {p : ℤ} {m : T.resSubgroup i M} :
    m ∈ G.stepPiece (pos i) x P p ↔ m.1 ∈ P p := Iff.rfl

lemma mem_stepPiece_neg {P : ℤ → Submodule k M} {p : ℤ} {f : T.coindSubgroup i M} :
    f ∈ G.stepPiece (neg i) x P p ↔
      ∀ a, ∀ b ∈ G.piece a, f.1 b ∈ P (p - coindShift R i x + a) :=
  G.mem_homPiece

lemma finite_res [IsNoetherianRing k] [Module.Finite k M] :
    Module.Finite k ((T.res i).obj M : ModuleCat.{v} B) :=
  Module.Finite.of_injective (resVal i M) resVal_injective

include G in
lemma finite_coind [IsNoetherianRing k] [Module.Finite k M] (hM : T.HasWeight M x) :
    Module.Finite k ((T.coind i).obj M : ModuleCat.{v} B) := by
  classical
  obtain ⟨y, -, hy⟩ := hM
  obtain ⟨S, hS⟩ := G.fg_shift_block i y
  let ev : (B →ₗ[k] M) →ₗ[k] (S → M) :=
    LinearMap.pi fun b : S => LinearMap.applyₗ (b : B)
  refine Module.Finite.of_injective (ev ∘ₗ coindVal i M)
    ((injective_iff_map_eq_zero _).2 fun f hf => coindVal_injective ?_)
  rw [map_zero]
  refine LinearMap.ext fun b => ?_
  have hspan : T.shift i (T.block y) * b ∈ Submodule.span k (S : Set B) := by
    rw [hS]; exact ⟨b, rfl⟩
  rw [← show (f : T.coindSubgroup i M).1 (T.shift i (T.block y) * b) = coindVal i M f b from
    apply_shift_block_mul hy _ b]
  refine (Submodule.span_le (p := LinearMap.ker (coindVal i M f))).2 (fun c hc => ?_) hspan
  exact congrFun hf ⟨c, hc⟩

variable {P : ℤ → Submodule k M}

lemma shift_mul_mem_iSup_piece {c b : B} (hc : c ∈ ⨆ a, G.piece a) (hb : b ∈ ⨆ a, G.piece a) :
    T.shift i c * b ∈ ⨆ a, G.piece a := by
  have : T.shift i c ∈ ⨆ a, G.piece a := by
    induction hc using Submodule.iSup_induction' with
    | mem d v hv => exact Submodule.mem_iSup_of_mem d (G.shift_mem i hv)
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  generalize T.shift i c = s at this ⊢
  induction this using Submodule.iSup_induction' with
  | mem d v hv =>
    induction hb using Submodule.iSup_induction' with
    | mem a w hw => exact Submodule.mem_iSup_of_mem (d + a) (G.mul_mem hv hw)
    | zero => rw [mul_zero]; exact zero_mem _
    | add w w' _ _ hw hw' => rw [mul_add]; exact add_mem hw hw'
  | zero => rw [zero_mul]; exact zero_mem _
  | add v w _ _ hv hw => rw [add_mul]; exact add_mem hv hw

/-- The components of a coinduced map on the span of the pieces of `B`. -/
lemma exists_component [IsNoetherianRing k] (h : T.IsGradedModule G x M P)
    (f : T.coindSubgroup i M) :
    ∃ g : ℤ → (⨆ a, G.piece a : Submodule k B) →ₗ[k] M,
      (∀ p a (b : (⨆ a, G.piece a : Submodule k B)), (b : B) ∈ G.piece a → g p b ∈ P (p + a)) ∧
      (∀ p c (hc : c ∈ ⨆ a, G.piece a) b (hb : b ∈ ⨆ a, G.piece a),
        g p ⟨_, G.shift_mul_mem_iSup_piece (i := i) hc hb⟩ = c • g p ⟨b, hb⟩) ∧
      ∀ a (b : (⨆ a, G.piece a : Submodule k B)), (b : B) ∈ G.piece a → ∀ S : Finset ℤ,
        (∀ q, P q ≠ ⊥ → q - a ∈ S) →
        ∑ p ∈ S, g p b = f.1 b := by
  classical
  obtain ⟨π, hπmem, hπself, hπne⟩ := Submodule.exists_projection h.indep h.iSup_eq_top
  have hπsmul : ∀ {d : ℤ} {b : B}, b ∈ G.piece d → ∀ q m, π (d + q) (b • m) = b • π q m := by
    intro d b hb q m
    have hm : m ∈ iSup P := h.iSup_eq_top ▸ Submodule.mem_top
    induction hm using Submodule.iSup_induction' with
    | mem r m hm =>
      rcases eq_or_ne r q with rfl | hr
      · rw [hπself _ _ hm, hπself _ _ (h.smul_mem hb hm)]
      · rw [hπne _ _ hr _ hm, hπne _ _ (by omega) _ (h.smul_mem hb hm), smul_zero]
    | zero => simp
    | add m n _ _ hm hn => simp [smul_add, hm, hn]
  let e := (DirectSum.coeLinearMap G.piece).codRestrict (⨆ a, G.piece a) fun z =>
    DirectSum.range_coeLinearMap.le ⟨z, rfl⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b hab => G.iSupIndep_piece.dfinsupp_lsum_injective (congrArg Subtype.val hab),
      fun z => ?_⟩
    obtain ⟨a, ha⟩ : (z : B) ∈ LinearMap.range (DirectSum.coeLinearMap G.piece) :=
      DirectSum.range_coeLinearMap.ge z.2
    exact ⟨a, Subtype.ext ha⟩
  let g : ℤ → (⨆ a, G.piece a : Submodule k B) →ₗ[k] M := fun p =>
    DirectSum.toModule k ℤ M (fun a => π (p + a) ∘ₗ f.1 ∘ₗ (G.piece a).subtype) ∘ₗ
      (LinearEquiv.ofBijective e he).symm.toLinearMap
  have hg : ∀ p a (b : (⨆ a, G.piece a : Submodule k B)), (b : B) ∈ G.piece a →
      g p b = π (p + a) (f.1 b) := by
    intro p a b hb
    have h1 : (LinearEquiv.ofBijective e he).symm b =
        DirectSum.of (fun a => G.piece a) a ⟨b, hb⟩ :=
      (LinearEquiv.symm_apply_eq _).2 (Subtype.ext
        (DirectSum.coeLinearMap_of G.piece a ⟨b, hb⟩).symm)
    show DirectSum.toModule k ℤ M _ ((LinearEquiv.ofBijective e he).symm b) = _
    rw [h1, ← DirectSum.lof_eq_of k, DirectSum.toModule_lof]
    rfl
  refine ⟨g, fun p a b hb => hg p a b hb ▸ hπmem _ _, fun p c hc => ?_, fun a b hb S hS => ?_⟩
  · induction hc using Submodule.iSup_induction' with
    | mem d v hv =>
      intro b hb
      induction hb using Submodule.iSup_induction' with
      | mem a w hw =>
        rw [hg p (d + a) _ (G.mul_mem (G.shift_mem i hv) hw), hg p a ⟨w, _⟩ hw, f.2.2,
          show p + (d + a) = d + (p + a) by ring, hπsmul hv]
      | zero =>
        rw [show (⟨(0 : B), _⟩ : (⨆ a, G.piece a : Submodule k B)) = 0 from rfl, map_zero,
          smul_zero]
        convert map_zero (g p) using 2
        exact Subtype.ext (mul_zero _)
      | add w w' hw hw' ih ih' =>
        rw [show (⟨w + w', _⟩ : (⨆ a, G.piece a : Submodule k B)) = ⟨w, hw⟩ + ⟨w', hw'⟩ from rfl,
          map_add, smul_add, ← ih, ← ih', ← map_add]
        exact congrArg _ (Subtype.ext (mul_add _ _ _))
    | zero =>
      intro b hb
      rw [zero_smul]
      convert map_zero (g p) using 2
      exact Subtype.ext (show T.shift i 0 * b = 0 by rw [map_zero, zero_mul])
    | add v w hv hw ih ih' =>
      intro b hb
      rw [add_smul, ← ih b hb, ← ih' b hb, ← map_add]
      exact congrArg _ (Subtype.ext
        (show T.shift i (v + w) * b = _ by rw [map_add, add_mul]; rfl))
  · simp only [hg _ a b hb]
    generalize f.1 b = v
    have hv : v ∈ iSup P := h.iSup_eq_top ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem q v hv =>
      by_cases hv0 : v = 0
      · simp [hv0]
      rw [Finset.sum_eq_single (q - a)]
      · rw [sub_add_cancel, hπself _ _ hv]
      · exact fun p _ hp => hπne _ _ (by omega) _ hv
      · exact fun hp => absurd (hS q fun hb => hv0 (by rw [hb] at hv; exact hv)) hp
    | zero => simp
    | add v w _ _ hv hw => simp [Finset.sum_add_distrib, hv, hw]

/-- Coinduced maps are sums of homogeneous ones. -/
lemma iSup_stepPiece_neg [IsNoetherianRing k] (h : T.IsGradedModule G x M P) {y : Y}
    (hy : T.InBlock M y) : ⨆ p, G.stepPiece (neg i) x P p = ⊤ := by
  classical
  refine eq_top_iff.2 fun f₀ _ => ?_
  let f : T.coindSubgroup i M := f₀
  obtain ⟨g₀, hmem, hequi, hsum₀⟩ := G.exists_component h f
  let cut : B →ₗ[k] (⨆ a, G.piece a : Submodule k B) :=
    (LinearMap.mulLeft k (T.shift i (T.block y))).codRestrict _ (G.shift_block_mul_mem i y)
  have hblock : T.block y ∈ ⨆ a, G.piece a := Submodule.mem_iSup_of_mem 0 (G.block_mem y)
  have hcut : ∀ p z hz, g₀ p (cut z) = g₀ p ⟨z, hz⟩ := fun p z hz =>
    (hequi p _ hblock z hz).trans (hy _)
  let g : ℤ → B →ₗ[k] M := fun p => g₀ p ∘ₗ cut
  have hcoind : ∀ p, g p ∈ T.coindSubgroup i M := fun p => by
    refine ⟨fun b => congrArg (g₀ p) (Subtype.ext ?_), fun c b => ?_⟩
    · show T.shift i (T.block y) * (T.e i * b) = T.shift i (T.block y) * b
      rw [← mul_assoc, shift_mul_e]
    · have hbc : T.block y * c ∈ ⨆ a, G.piece a := G.block_mul_mem y c
      have hmem' : T.shift i (T.block y * c) * b ∈ ⨆ a, G.piece a := by
        rw [map_mul, mul_assoc]; exact G.shift_block_mul_mem i y _
      have hstep : cut (T.shift i c * b) = ⟨_, hmem'⟩ :=
        Subtype.ext (show T.shift i (T.block y) * (T.shift i c * b) =
          T.shift i (T.block y * c) * b by rw [map_mul, mul_assoc])
      show g₀ p (cut (T.shift i c * b)) = c • g₀ p (cut b)
      rw [← block_smul hy c, hstep, ← hequi p _ hbc _ (cut b).2, ← hcut p _ hmem']
      refine congrArg _ (Subtype.ext ?_)
      show T.shift i (T.block y) * (T.shift i (T.block y * c) * b) =
        T.shift i (T.block y * c) * (T.shift i (T.block y) * b)
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, T.block_comm y (T.block y * c)]
  have hdeg : ∀ p, (⟨g p, hcoind p⟩ : T.coindSubgroup i M) ∈
      (G.stepPiece (neg i) x P (p + coindShift R i x) : Submodule k _) := fun p =>
    G.mem_stepPiece_neg.2 fun a b hb => by
      rw [add_sub_cancel_right]
      exact hmem p a (cut b) (zero_add a ▸ G.mul_mem (G.shift_mem i (G.block_mem y)) hb)
  obtain ⟨S, hS⟩ := G.fg_shift_block i y
  have hSB : ∀ s ∈ S, ∃ A : Finset ℤ, s ∈ ⨆ a ∈ A, G.piece a := fun s hs => by
    obtain ⟨b, rfl⟩ : s ∈ LinearMap.range (LinearMap.mulLeft k (T.shift i (T.block y))) :=
      hS ▸ Submodule.subset_span hs
    exact Submodule.mem_iSup_iff_exists_finset.1 (G.shift_block_mul_mem i y b)
  choose A hA using hSB
  let A₀ : Finset ℤ := S.attach.biUnion fun s => A s.1 s.2
  have := h.finite
  have hfin := Submodule.finite_ne_bot_of_iSupIndep h.indep
  let P₀ : Finset ℤ := (hfin.toFinset ×ˢ A₀).image fun qa => qa.1 - qa.2
  have hP₀ : ∀ a ∈ A₀, ∀ q, P q ≠ ⊥ → q - a ∈ P₀ := fun a ha q hq =>
    Finset.mem_image.2 ⟨(q, a), Finset.mem_product.2 ⟨hfin.mem_toFinset.2 hq, ha⟩, rfl⟩
  have hle : (⨆ a : {a // a ∈ A₀}, G.piece a.1) ≤ ⨆ a, G.piece a := iSup_comp_le G.piece _
  have hsumB : ∀ z ∈ ⨆ a ∈ A₀, G.piece a, ∀ hz, ∑ p ∈ P₀, g₀ p ⟨z, hz⟩ = f.1 z := by
    intro z hz
    rw [iSup_subtype'] at hz
    induction hz using Submodule.iSup_induction' with
    | mem a w hw => exact fun hz => hsum₀ _ ⟨w, hz⟩ hw _ (hP₀ _ a.2)
    | zero =>
      intro hz
      rw [map_zero]
      exact Finset.sum_eq_zero fun p _ => map_zero (g₀ p)
    | add v w hv hw ih ih' =>
      intro hz
      have hv' : v ∈ ⨆ a, G.piece a := hle hv
      have hw' : w ∈ ⨆ a, G.piece a := hle hw
      rw [map_add, ← ih hv', ← ih' hw', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => map_add (g₀ p) ⟨v, hv'⟩ ⟨w, hw'⟩
  have hsum : f₀ = ∑ p ∈ P₀, ((⟨g p, hcoind p⟩ : T.coindSubgroup i M) :
      ((T.action.G (neg i)).obj M : ModuleCat.{v} B)) := by
    refine coindVal_injective (T := T) (LinearMap.ext fun b => Eq.trans ?_
      (LinearMap.congr_fun (map_sum (coindVal (T := T) i M) _ P₀).symm b))
    rw [LinearMap.sum_apply]
    show f.1 b = ∑ p ∈ P₀, g₀ p (cut b)
    rw [← apply_shift_block_mul hy f b]
    have hmem : T.shift i (T.block y) * b ∈ Submodule.span k (S : Set B) := hS ▸ ⟨b, rfl⟩
    exact (hsumB _ ((Submodule.span_le.2 fun s hs => (iSup₂_le fun a ha =>
      le_iSup₂_of_le a (Finset.mem_biUnion.2 ⟨⟨s, hs⟩, S.mem_attach _, ha⟩) le_rfl :
        (⨆ a ∈ A s hs, G.piece a) ≤ ⨆ a ∈ A₀, G.piece a) (hA s hs)) hmem) (cut b).2).symm
  rw [hsum]
  exact sum_mem fun p _ => Submodule.mem_iSup_of_mem _ (hdeg p)

/-- The functor of a signed colour keeps graded modules, and shifts the weight by its root. -/
theorem isGradedModule_step [IsNoetherianRing k] (h : T.IsGradedModule G x M P)
    (hw : ∀ s, T.HasWeight ((T.action.G s).obj M) (x + R.toGeneralized.signedRoot s))
    (s : SignedIndex I) :
    T.IsGradedModule G (x + R.toGeneralized.signedRoot s) ((T.action.G s).obj M)
      (G.stepPiece s x P) := by
  classical
  have hM := h.finite
  cases s with
  | pos i =>
    refine ⟨hw (pos i), finite_res, ?_, ?_, ?_⟩
    · refine eq_top_iff.2 fun m _ => ?_
      have key : iSup P ≤ (⨆ p, G.stepPiece (pos i) x P p).comap (resProj i M) :=
        iSup_le fun p v hv => Submodule.mem_iSup_of_mem p (by
          have := h.smul_mem (G.shift_mem i G.one_mem) hv
          rwa [zero_add] at this)
      rw [← show resProj i M (resVal i M m) = m from resVal_injective (m : T.resSubgroup i M).2]
      exact key (h.iSup_eq_top ▸ Submodule.mem_top)
    · refine iSupIndep_def.2 fun p => Submodule.disjoint_def.2 fun m hm hm' => resVal_injective ?_
      refine Eq.trans ?_ (map_zero (resVal i M)).symm
      exact Submodule.disjoint_def.1 (h.indep p) _ hm ((iSup₂_le fun q hq w hw' =>
        Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hq hw') :
        (⨆ (q) (_ : q ≠ p), G.stepPiece (pos i) x P q) ≤
          (⨆ (q) (_ : q ≠ p), P q).comap (resVal i M)) hm')
    · intro a p b m hb hm
      exact h.smul_mem (G.shift_mem i hb) hm
  | neg i =>
    obtain ⟨y, hyx, hy⟩ := h.hasWeight
    set c := coindShift R i x
    refine ⟨hw (neg i), G.finite_coind h.hasWeight, ?_, ?_, ?_⟩
    · exact G.iSup_stepPiece_neg h hy
    · refine iSupIndep_def.2 fun p => Submodule.disjoint_def.2 fun f hf hf' =>
        coindVal_injective ?_
      refine Eq.trans ?_ (map_zero (coindVal i M)).symm
      refine LinearMap.ext fun b => ?_
      have hb : ∀ v ∈ ⨆ a, G.piece a, coindVal i M f v = 0 := by
        intro v hv
        induction hv using Submodule.iSup_induction' with
        | mem a v hv =>
          refine Submodule.disjoint_def.1 (h.indep (p - c + a)) _
            ((G.mem_homPiece.1 hf) a v hv) ((iSup₂_le fun q hq w hw' =>
            Submodule.mem_iSup_of_mem (q - c + a) (Submodule.mem_iSup_of_mem (by omega)
              (G.mem_homPiece.1 hw' a v hv)) :
            (⨆ (q) (_ : q ≠ p), G.stepPiece (neg i) x P q) ≤
              (⨆ (r) (_ : r ≠ p - c + a), P r).comap
                (LinearMap.applyₗ v ∘ₗ coindVal i M)) hf')
        | zero => exact map_zero _
        | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
      rw [← show (f : T.coindSubgroup i M).1 (T.shift i (T.block y) * b) = coindVal i M f b from
        apply_shift_block_mul hy _ b]
      exact hb _ (G.shift_block_mul_mem i y b)
    · intro a p b f hb hf
      refine G.mem_homPiece.2 fun a' c' hc' => ?_
      show (f : T.coindSubgroup i M).1 (c' * b) ∈ P (a + p - c + a')
      rw [show a + p - c + a' = p - c + (a' + a) by ring]
      exact G.mem_homPiece.1 hf _ _ (G.mul_mem hc' hb)

end Grading

end Canon.TwoKacMoody.Tower

end
