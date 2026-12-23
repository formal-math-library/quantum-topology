/-
The decompositions of Bruhat and Iwasawa for points over a larger field.
-/
import Canon.Lemmas.LanglandsTheory.LoopPosition.GroupExtension
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedPoints
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The decompositions of Bruhat and Iwasawa over a larger field

Lemmas only.  Let `G` be a split reductive group over `k` and let `K` be a field over `k`.  Every
point of `G` over `K` is a product of a point of the Borel subgroup, a representative of the Weyl
group over `k` and another point of the Borel subgroup.  If `O` is a valuation ring of `K` that
contains `k`, every point over `K` becomes one over `O` after multiplication by a point of the Borel
subgroup.

## Main definitions

* `HopfAlgebra.CellDatum.extension`: the cell datum over the larger field.

## Main results

* `HopfAlgebra.CellDatum.exists_borel_mul_mul`: the decomposition of Bruhat.
* `HopfAlgebra.CellDatum.exists_mul_mem_valuationSubring`: the decomposition of Iwasawa.
-/

noncomputable section

open Multiplicative (ofAdd)
open scoped TensorProduct

universe u

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- **The cell datum over a larger field**, with the same root datum, torus and root points. -/
def extension (L : Type u) [Field L] [Algebra k L] : CellDatum L (L ⊗[k] H) ι X Y where
  P := D.P
  torus := extensionTorus L D.torus
  root := fun i => extensionRoot L (D.root i)
  lneg := D.lneg
  lpos := D.lpos
  lneg_nodup := D.lneg_nodup
  lpos_nodup := D.lpos_nodup
  mem_lneg_iff := D.mem_lneg_iff
  isRootHom := fun i => by
    refine ⟨(AlgHom.range_eq_top _).1 (top_unique ?_), ?_, ?_⟩
    · rw [← Polynomial.adjoin_X, Algebra.adjoin_le_iff]
      rintro _ rfl
      obtain ⟨a, ha⟩ := (D.isRootHom i).1 Polynomial.X
      exact ⟨1 ⊗ₜ a, by simp [extensionRoot, extensionHom, ha]⟩
    · refine (extensionPoints H L _).injective ?_
      simp only [map_mul, extensionPoints_rootPoint]
      exact (D.isRootHom i).rootPoint_add _ _
    · refine (extensionPoints H L _).injective ?_
      simp only [map_mul, map_inv, extensionPoints_rootPoint, extensionPoints_torusPoint]
      exact (D.isRootHom i).conj_rootPoint _ _
  relation := fun i => by
    refine (extensionPoints H L _).injective ?_
    simp only [map_mul, map_inv, extensionPoints_rootPoint, extensionPoints_torusPoint]
    exact D.relation_map (coefficientsHom (k := k) L ℤ) (universalUnit L)
      (coefficientsHom_single L _)
  cell := by
    obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
    rw [bigCellMap_extension]
    let m := bigCellMap (D.torus : H →ₐ[k] AddMonoidAlgebra k X) D.root D.lneg D.lpos
    let e := cellExtensionHom (k := k) L ι X
    refine ⟨(cellExtensionHom_bijective (k := k) L ι).1.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (R := k) (M := L) m.toLinearMap hinj),
      1 ⊗ₜ f, (hf.map (Algebra.TensorProduct.includeRight (R := k) (A := L))).map e, fun a => ?_⟩
    obtain ⟨z, rfl⟩ := (cellExtensionHom_bijective (k := k) L ι).2 a
    suffices hz : ∃ (h : L ⊗[k] H) (n : ℕ), z * (1 ⊗ₜ m f) ^ n =
        Algebra.TensorProduct.map (AlgHom.id L L) m h by
      obtain ⟨h, n, hn⟩ := hz
      refine ⟨h, n, ?_⟩
      simp only [AlgHom.comp_apply]
      rw [← map_pow, ← map_mul]
      exact congrArg e (Eq.trans (by simp [m]) hn)
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul c p =>
      obtain ⟨h, n, hn⟩ := hsurj p
      exact ⟨c ⊗ₜ h, n, by simp [Algebra.TensorProduct.tmul_pow, ← hn, m]⟩
    | add z z' hz hz' =>
      obtain ⟨h, n, hn⟩ := hz
      obtain ⟨h', n', hn'⟩ := hz'
      refine ⟨h * (1 ⊗ₜ f) ^ n' + h' * (1 ⊗ₜ f) ^ n, n + n', ?_⟩
      simp only [map_add, map_mul, map_pow, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        ← hn, ← hn', pow_add]
      ring

variable (b : D.P.Base) {K : Type u} [Field K] [Algebra k K]

/-- The root points over the larger field. -/
theorem extensionPoints_x (i : ι) (c : K) :
    extensionPoints H K K ((D.extension K).x i c) = D.x i c :=
  extensionPoints_rootPoint K (D.root i) c

/-- The torus points over the larger field. -/
theorem extensionPoints_tor (t : Multiplicative X →* K) :
    extensionPoints H K K ((D.extension K).tor t) = D.tor t :=
  extensionPoints_torusPoint K D.torus t

/-- The Weyl representatives over the larger field. -/
theorem extensionPoints_w (i : ι) :
    extensionPoints H K K ((D.extension K).w i) = D.w i := by
  rw [w, w, map_mul, map_mul, extensionPoints_x]
  exact congrArg (fun g => D.x i 1 * g * D.x i 1) (D.extensionPoints_x (D.opp i) (-1))

/-- The Borel subgroup over the larger field. -/
theorem map_borelPoints_extension : ((D.extension K).borelPoints b).map
    (extensionPoints H K K).toMonoidHom = D.borel b K := by
  refine (MonoidHom.map_closure _ _).trans (congrArg Subgroup.closure ?_)
  rw [Set.image_union, ← Set.range_comp]
  refine congrArg₂ (· ∪ ·) (congrArg Set.range (funext D.extensionPoints_tor)) ?_
  ext g
  constructor
  · rintro ⟨_, ⟨i, hi, c, rfl⟩, rfl⟩
    exact ⟨i, hi, c, (D.extensionPoints_x i c).symm⟩
  · rintro ⟨i, hi, c, rfl⟩
    exact ⟨_, ⟨i, hi, c, rfl⟩, D.extensionPoints_x i c⟩

variable [Infinite k] [Finite ι] [D.P.IsReduced]

/-- **The decomposition of Bruhat over a larger field.** -/
theorem exists_borel_mul_mul (g : Points k H K) : ∃ u ∈ D.borel b K, ∃ n ∈ D.weylPoints b,
    ∃ v ∈ D.borel b K, g = u * pointsMap k H (Algebra.ofId k K) n * v := by
  have : Infinite K := .of_injective _ (algebraMap k K).injective
  have : (D.extension K).P.IsReduced := ‹D.P.IsReduced›
  obtain ⟨g, rfl⟩ := (extensionPoints H K K).surjective g
  obtain ⟨u, hu, n, hn, v, hv, rfl⟩ := (D.extension K).exists_bruhat b g
  have h : extensionPoints H K K n ∈
      (D.weylPoints b).map (pointsMap k H (Algebra.ofId k K)) := by
    have h1 : ((D.extension K).weylPoints b).map (extensionPoints H K K).toMonoidHom =
        (D.weylPoints b).map (pointsMap k H (Algebra.ofId k K)) := by
      refine (MonoidHom.map_closure _ _).trans
        ((congrArg Subgroup.closure ?_).trans (MonoidHom.map_closure _ _).symm)
      ext g
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨_, ⟨j, hj, rfl⟩, (D.map_w _ j).trans (D.extensionPoints_w j).symm⟩
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
        exact ⟨_, ⟨j, hj, rfl⟩, (D.extensionPoints_w j).trans (D.map_w _ j).symm⟩
    exact h1 ▸ ⟨n, hn, rfl⟩
  obtain ⟨n', hn', hn''⟩ := h
  have hB {p : Points K (K ⊗[k] H) K} (hp : p ∈ (D.extension K).borelPoints b) :
      extensionPoints H K K p ∈ D.borel b K :=
    (D.map_borelPoints_extension b).le ⟨p, hp, rfl⟩
  refine ⟨_, hB hu, n', hn', _, hB hv, ?_⟩
  rw [map_mul, map_mul]
  exact congrArg (· * _) (congrArg (_ * ·) hn''.symm)

/-- In the Borel subgroup, the points of a simple root split off on the right, with a factor that
the simple representative keeps in the Borel subgroup. -/
theorem exists_mul_x_of_mem_borel {j : ι} (hj : j ∈ b.support) {u : Points k H K}
    (hu : u ∈ D.borel b K) :
    ∃ u' c, u = u' * D.x j c ∧ D.w j * u' * (D.w j)⁻¹ ∈ D.borel b K := by
  have : Infinite K := .of_injective _ (algebraMap k K).injective
  have : (D.extension K).P.IsReduced := ‹D.P.IsReduced›
  rw [← D.map_borelPoints_extension b] at hu ⊢
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨u', c, rfl, h⟩ := (D.extension K).exists_mul_x_of_mem_borelPoints b hj hu
  refine ⟨extensionPoints H K K u', c,
    (map_mul _ _ _).trans (congrArg _ (D.extensionPoints_x j c)), _, h, ?_⟩
  rw [← D.extensionPoints_w j]
  simp

/-- **The decomposition of Iwasawa** for a valuation ring that contains the field. -/
theorem exists_mul_mem_valuationSubring (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) (g : Points k H K) :
    ∃ p ∈ D.borel b K, ∀ f : H, (g * p).toAlgHom f ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  let G := (pointsMap k H A.val).range
  have hx (i : ι) {c : K} (hc : c ∈ O) : D.x i c ∈ G := ⟨D.x i ⟨c, hc⟩, D.map_x _ _ _⟩
  have hw (i : ι) : D.w i ∈ G := ⟨D.w i, D.map_w _ _⟩
  have hB {i : ι} (hi : b.IsPos i) (c : K) : D.x i c ∈ D.borel b K :=
    Subgroup.subset_closure (Or.inr ⟨i, hi, c, rfl⟩)
  have hT (i : ι) (a : Kˣ) : D.cotor i a ∈ D.borel b K :=
    Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
  have hopp (j : ι) (hj : b.IsPos j) (d : K) :
      ∃ p ∈ D.borel b K, ∃ h ∈ G, D.x (D.opp j) d = p * h := by
    obtain hd | hd := O.mem_or_inv_mem d
    · exact ⟨1, one_mem _, _, hx _ hd, (one_mul _).symm⟩
    · obtain rfl | h0 := eq_or_ne d 0
      · exact ⟨1, one_mem _, _, hx _ O.zero_mem, (one_mul _).symm⟩
      · refine ⟨_, mul_mem (hB hj d⁻¹) (hT j (-(Units.mk0 d h0)⁻¹)), _,
          mul_mem (hw j) (hx j hd), ?_⟩
        rw [← mul_assoc]
        exact D.x_neg_eq j (Units.mk0 d h0)
  have hstep {j : ι} (hj : j ∈ b.support) {p h : Points k H K} (hp : p ∈ D.borel b K)
      (hh : h ∈ G) : ∃ p' ∈ D.borel b K, ∃ h' ∈ G, D.w j * (p * h) = p' * h' := by
    obtain ⟨u, c, rfl, hu⟩ := D.exists_mul_x_of_mem_borel b hj hp
    obtain ⟨a, -, ha⟩ := D.exists_w_x D.exists_addMonoidHom_ne_zero j j
    obtain ⟨p', hp', h', hh', he⟩ :=
      hopp j (b.isPos_of_mem_support hj) (algebraMap k K a * c)
    refine ⟨_, mul_mem hu hp', _, mul_mem hh' (mul_mem (hw j) hh), ?_⟩
    rw [mul_assoc _ p', ← mul_assoc p', ← he, ← ha]
    group
  have hW {n : Points k H k} (hn : n ∈ D.weylPoints b) : ∀ p ∈ D.borel b K, ∀ h ∈ G,
      ∃ p' ∈ D.borel b K, ∃ h' ∈ G, pointsMap k H (Algebra.ofId k K) n * (p * h) = p' * h' := by
    induction hn using Subgroup.closure_induction'' with
    | mem n h =>
      obtain ⟨j, hj, rfl⟩ := h
      rw [D.map_w]
      exact fun p hp h hh => hstep hj hp hh
    | inv_mem n h =>
      obtain ⟨j, hj, rfl⟩ := h
      intro p hp h hh
      obtain ⟨p', hp', h', hh', he⟩ := hstep hj hp hh
      refine ⟨_, mul_mem (hT j (-1)) hp', h', hh', ?_⟩
      have hinv : (D.w j : Points k H K)⁻¹ = D.cotor j (-1 : Kˣ) * D.w j := by
        rw [← x_mul_x_mul_x, w]
        simp only [mul_inv_rev, x_inv, inv_neg, inv_one, Units.val_neg, Units.val_one, neg_neg,
          mul_assoc]
      rw [map_inv, D.map_w, hinv, mul_assoc, he, mul_assoc]
    | one => exact fun p hp h hh => ⟨p, hp, h, hh, by rw [map_one, one_mul]⟩
    | mul n m _ _ hn hm =>
      intro p hp h hh
      obtain ⟨p', hp', h', hh', he⟩ := hm p hp h hh
      rw [map_mul, mul_assoc, he]
      exact hn p' hp' h' hh'
  obtain ⟨u, hu, n, hn, v, hv, he⟩ := D.exists_borel_mul_mul b g⁻¹
  obtain ⟨p, hp, h, hh, he'⟩ := hW hn v hv 1 (one_mem _)
  have hg : g * (u * p) ∈ G := by
    rw [← inv_inv g, he, mul_assoc u, ← mul_one v, he']
    simpa using inv_mem hh
  obtain ⟨q, hq⟩ := hg
  exact ⟨_, mul_mem hu hp, fun f => hq ▸ (q.toAlgHom f).2⟩

end HopfAlgebra.CellDatum

end
