import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.FinsetComplex
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite families of cocycles

If the ordered complex of a system of modules has finitely generated cohomology, finitely many
families generate all families killed by the alternating differential up to its image
(`exists_finite_cocycle_generators`).
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace OblomkovRozansky

/-- Finite homology of a short complex gives finitely many generators of the cycles up to
boundaries. -/
theorem exists_generators_of_finite_homology {B : Type u} [CommRing B]
    (S : ShortComplex (ModuleCat.{u} B)) (h : Module.Finite B S.homology) :
    ∃ (s : ℕ) (c : Fin s → S.X₂), (∀ a, S.g (c a) = 0) ∧ ∀ z, S.g z = 0 →
      ∃ (b : Fin s → B) (y : S.X₁), z = (∑ a, b a • c a) + S.f y := by
  have : Module.Finite B (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    Module.Finite.equiv S.moduleCatHomologyIso.toLinearEquiv
  obtain ⟨s, c, hc⟩ := Module.Finite.exists_fin (R := B)
    (M := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
  choose e he using fun a => Submodule.mkQ_surjective _ (c a)
  refine ⟨s, fun a => (e a).1, fun a => (e a).2, fun z hz => ?_⟩
  have hzc : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles) ⟨z, hz⟩ ∈
      Submodule.span B (Set.range c) := hc.symm ▸ Submodule.mem_top
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hzc
  have hzero : (⟨z, hz⟩ : LinearMap.ker S.g.hom) - ∑ a, b a • e a ∈
      LinearMap.range S.moduleCatToCycles := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, ← hb,
      ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, he, sub_self]
  obtain ⟨y, hy⟩ := hzero
  refine ⟨b, y, ?_⟩
  have h := congrArg Subtype.val hy
  simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at h
  show z = (∑ a, b a • (e a).1) + S.f.hom y
  rw [show S.f.hom y = _ from h, add_sub_cancel]

variable {B : Type u} [CommRing B] {ι : Type} [Fintype ι] [LinearOrder ι]
  {G : Finset ι ⥤ ModuleCat.{u} B}

variable (G) in
/-- The alternating sum of the restrictions of a family. -/
def familyBoundary (y : ∀ s, G.obj s) (s : Finset ι) : G.obj s :=
  ∑ i ∈ s, FinsetComplex.sign i s • FinsetComplex.trans G (Finset.erase_subset i s) (y (s.erase i))

omit [Fintype ι] in
/-- The alternating sum with another decision of equality of the indices. -/
theorem familyBoundary_eq [d : DecidableEq ι] (y : ∀ s, G.obj s) (s : Finset ι) :
    familyBoundary G y s = ∑ i ∈ s,
      FinsetComplex.sign i s • FinsetComplex.trans G (Finset.erase_subset i s) (y (s.erase i)) := by
  obtain rfl : d = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  rfl

/-- A component of the differential of the complex of families. -/
theorem proj_d_apply (m : ℕ) {t : Finset ι} (ht : t.card = m + 2) (z : ↑(FinsetComplex.obj G m)) :
    FinsetComplex.proj G (m + 1) t (FinsetComplex.d G m z) =
      familyBoundary G (fun s => FinsetComplex.proj G m s z) t := by
  rw [← ConcreteCategory.comp_apply, FinsetComplex.d_proj G m ht, familyBoundary]
  show (∑ i ∈ t, FinsetComplex.sign i t • (FinsetComplex.proj G m (t.erase i) ≫
    FinsetComplex.trans G (Finset.erase_subset i t))).hom z = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  rfl

omit [LinearOrder ι] in
/-- A family as an element of the complex. -/
theorem exists_proj_eq (m : ℕ) (x : ∀ s, G.obj s) :
    ∃ z : ↑(FinsetComplex.obj G m), ∀ s, s.card = m + 1 → FinsetComplex.proj G m s z = x s :=
  ⟨(ModuleCat.piIsoPi fun s : FinsetComplex.Simplex ι m => G.obj s.1).inv fun s => x s.1,
    fun s hs => by
      rw [FinsetComplex.proj, dif_pos hs]
      exact ModuleCat.piIsoPi_inv_kernel_ι_apply
        (fun s : FinsetComplex.Simplex ι m => G.obj s.1) ⟨s, hs⟩ _⟩

omit [LinearOrder ι] in
/-- An element of the complex is determined by its components. -/
theorem obj_ext {m : ℕ} {z z' : ↑(FinsetComplex.obj G m)}
    (h : ∀ s, s.card = m + 1 → FinsetComplex.proj G m s z = FinsetComplex.proj G m s z') :
    z = z' :=
  Concrete.limit_ext _ z z' fun ⟨s⟩ => by simpa [FinsetComplex.proj, s.2] using h s.1 s.2

/-- **Finitely many families generate the cocycles up to boundaries** if the cohomology is
finitely generated. -/
theorem exists_finite_cocycle_generators
    (h : ∀ q, Module.Finite B ((FinsetComplex.complex G).homology q)) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → ∀ s, G.obj s),
      ∀ x : ∀ s, G.obj s, (∀ t, 1 < t.card → familyBoundary G x t = 0) →
        ∃ (b : κ → B) (y : ∀ s, G.obj s), y ∅ = 0 ∧
          ∀ t, t.Nonempty → x t = (∑ a, b a • c a t) + familyBoundary G y t := by
  have h0 : ∃ (s : ℕ) (c : Fin s → ↑(FinsetComplex.obj G 0)), ∀ z,
      FinsetComplex.d G 0 z = 0 → ∃ b : Fin s → B, z = ∑ a, b a • c a := by
    obtain ⟨s, c, -, hc⟩ := exists_generators_of_finite_homology
      ((FinsetComplex.complex G).sc' 0 0 1)
      (have := h 0; Module.Finite.equiv ((FinsetComplex.complex G).homologyIsoSc' 0 0 1
        (by simp) (by simp)).toLinearEquiv)
    refine ⟨s, c, fun z hz => ?_⟩
    obtain ⟨b, y, hy⟩ := hc z (by
      show (FinsetComplex.complex G).d 0 1 z = 0
      rw [FinsetComplex.complex_d]; exact hz)
    refine ⟨b, hy.trans (add_eq_left.2 ?_)⟩
    show (FinsetComplex.complex G).d 0 0 y = 0
    rw [(FinsetComplex.complex G).shape 0 0 (by simp)]
    rfl
  have h1 : ∀ m, ∃ (s : ℕ) (c : Fin s → ↑(FinsetComplex.obj G (m + 1))), ∀ z,
      FinsetComplex.d G (m + 1) z = 0 →
        ∃ (b : Fin s → B) (y : ↑(FinsetComplex.obj G m)),
          z = (∑ a, b a • c a) + FinsetComplex.d G m y := fun m => by
    obtain ⟨s, c, -, hc⟩ := exists_generators_of_finite_homology
      ((FinsetComplex.complex G).sc' m (m + 1) (m + 2))
      (have := h (m + 1); Module.Finite.equiv ((FinsetComplex.complex G).homologyIsoSc' m (m + 1)
        (m + 2) (by simp) (by simp [add_assoc])).toLinearEquiv)
    refine ⟨s, c, fun z hz => ?_⟩
    obtain ⟨b, y, hy⟩ := hc z (by
      show (FinsetComplex.complex G).d (m + 1) (m + 2) z = 0
      rw [FinsetComplex.complex_d]; exact hz)
    refine ⟨b, y, hy.trans (congrArg (_ + ·) ?_)⟩
    show (FinsetComplex.complex G).d m (m + 1) y = _
    rw [FinsetComplex.complex_d]
    rfl
  obtain ⟨s₀, c₀, hc₀⟩ := h0
  choose s c hc using h1
  set N := Fintype.card ι
  let c' : Fin s₀ ⊕ (Σ m : Fin N, Fin (s m)) → ∀ t, G.obj t := fun a t =>
    match a with
    | .inl a => FinsetComplex.proj G 0 t (c₀ a)
    | .inr ⟨m, a⟩ => FinsetComplex.proj G (m + 1) t (c m a)
  refine ⟨_, inferInstance, c', fun x hx => ?_⟩
  choose z hz using fun m => exists_proj_eq m x
  have hzd : ∀ m, FinsetComplex.d G m (z m) = 0 := fun m => by
    refine obj_ext fun t ht => ?_
    rw [map_zero, proj_d_apply m ht]
    refine Eq.trans ?_ (hx t (by omega))
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [hz m _ (by rw [Finset.card_erase_of_mem hi, ht]; rfl)]
  obtain ⟨b₀, hb₀⟩ := hc₀ (z 0) (hzd 0)
  choose b y hy using fun m => hc m (z (m + 1)) (hzd (m + 1))
  let y' : ∀ t, G.obj t := fun t =>
    if t.Nonempty then FinsetComplex.proj G (t.card - 1) t (y (t.card - 1)) else 0
  refine ⟨fun a => match a with
    | .inl a => b₀ a
    | .inr ⟨m, a⟩ => b m a, y', if_neg Finset.not_nonempty_empty, fun t ht => ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  dsimp only [c']
  rcases Nat.lt_or_ge t.card 2 with h2 | h2
  · have h1 : t.card = 0 + 1 := by
      have := ht.card_pos
      omega
    have hB : familyBoundary G y' t = 0 := Finset.sum_eq_zero fun i hi => by
      have he : t.erase i = ∅ := Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem hi, h1])
      have hy0 : y' (t.erase i) = 0 := if_neg (by rw [he]; exact Finset.not_nonempty_empty)
      rw [hy0, map_zero, smul_zero]
    have hS : ∑ m : Fin N, ∑ a, b m a • FinsetComplex.proj G (m + 1) t (c m a) = 0 :=
      Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun a _ => by
        rw [FinsetComplex.proj, dif_neg (by omega)]
        exact smul_zero _
    rw [hB, add_zero, ← hz 0 t h1, hb₀, map_sum]
    refine Eq.trans ?_ ((congrArg (_ + ·) hS).trans (add_zero _)).symm
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  · obtain ⟨m, hm⟩ : ∃ m, t.card = m + 2 := ⟨t.card - 2, by omega⟩
    have hmN : m < N := by
      have := Finset.card_le_univ t
      omega
    have hS0 : ∑ a, b₀ a • FinsetComplex.proj G 0 t (c₀ a) = 0 :=
      Finset.sum_eq_zero fun a _ => by
        rw [FinsetComplex.proj, dif_neg (by omega)]
        exact smul_zero _
    have hB : familyBoundary G y' t =
        familyBoundary G (fun s => FinsetComplex.proj G m s (y m)) t :=
      Finset.sum_congr rfl fun i hi => by
        have he : (t.erase i).card = m + 1 := by rw [Finset.card_erase_of_mem hi, hm]; rfl
        have hy' : y' (t.erase i) = FinsetComplex.proj G m (t.erase i) (y m) := by
          rw [show y' (t.erase i) = _ from if_pos (Finset.card_pos.1 (by omega))]
          rw [he]
          rfl
        rw [hy']
    rw [hS0, zero_add, Finset.sum_eq_single (⟨m, hmN⟩ : Fin N), hB, ← proj_d_apply m hm,
      ← hz (m + 1) t hm, hy m, map_add, map_sum]
    · exact congrArg (· + _) (Finset.sum_congr rfl fun a _ => map_smul _ _ _)
    · intro k _ hk
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [FinsetComplex.proj, dif_neg fun e => hk (Fin.ext (by simp only; omega))]
      exact smul_zero _
    · exact fun h => absurd (Finset.mem_univ _) h

end OblomkovRozansky
