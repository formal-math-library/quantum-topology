/-
Criteria for cuspidal elements of a vertex group of a tree of pieces.
-/
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Centraliser
import Canon.Lemmas.Manifold3.Pattern.Cuspidal
import Canon.Lemmas.Manifold3.Pattern.KeptFaces

/-!
# Criteria for cuspidal elements

An element of a vertex group is cuspidal when it has an independent commuting partner there.
Conjugates in the vertex group, powers
and roots in the vertex group of cuspidal elements are cuspidal. The retraction of the Coxeter group
onto the faces at a vertex gives one of the reflection group of the parent onto the vertex group,
defined on the elements over the stabiliser of the vertex.

## Main definitions

* `Manifold3.Pattern.TreeOfPieces.vertexRetract`: the retraction.

## Main results

* `Manifold3.Pattern.TreeOfPieces.isCuspidal_keptToParent_iff`
* `Manifold3.Pattern.TreeOfPieces.isCuspidal_of_commute`
* `Manifold3.Pattern.TreeOfPieces.isCuspidal_gen_mul_gen`
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Function SemidirectProduct

noncomputable section

/-- Two commuting elements with no relation between their powers give an embedding of the plane
lattice. -/
theorem Commute.exists_monoidHom_zpow {H : Type*} [Group H] {a b : H} (hab : Commute a b)
    (hind : ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) :
    ∃ f : Multiplicative (ℤ × ℤ) →* H, Injective f ∧
      ∀ i j : ℤ, f (Multiplicative.ofAdd (i, j)) = a ^ i * b ^ j := by
  refine ⟨MonoidHom.mk' (fun q => a ^ q.toAdd.1 * b ^ q.toAdd.2) fun q r => ?_, ?_, fun i j => rfl⟩
  · simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    exact (hab.zpow_zpow _ _).mul_mul_mul_comm _ _
  · refine (injective_iff_map_eq_one _).2 fun q hq => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
    obtain ⟨rfl, rfl⟩ := hind i j hq
    rfl

namespace CoxeterExtension

variable {G F : Type*} [Group G] {D : SimpleGraph F}

/-- The subgroup of a set of generators is the image of the retraction to it. -/
theorem mem_setGroup_iff_coxeterRetraction {U : Set F} {x : D.coxeterMatrix.Group} :
    x ∈ setGroup D U ↔ D.coxeterRetraction U x = x := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      exact SimpleGraph.coxeterRetraction_simple_of_mem _ hv
    | one => exact map_one _
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
    | inv _ _ h => rw [map_inv, h]
  · intro h
    rw [← h]
    clear h
    induction x using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => simp [one_mem]
    | mul_simple_left x v ih =>
      rw [map_mul]
      refine mul_mem ?_ ih
      by_cases hv : v ∈ U
      · rw [SimpleGraph.coxeterRetraction_simple_of_mem _ hv]
        exact simple_mem_setGroup D hv
      · rw [SimpleGraph.coxeterRetraction_simple_of_notMem _ hv]
        exact one_mem _

end CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

open CoxeterExtension

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- Cuspidality is read in the reflection group of the child. -/
theorem isCuspidal_keptToParent_iff {x : V} {z : Ext (𝒯.isInvariant_keptGraph x)} :
    𝒯.IsCuspidal hD x (𝒯.keptToParent hD x z) ↔
      ∃ (f : Multiplicative (ℤ × ℤ) →* Ext (𝒯.isInvariant_childGraph x)) (n : ℕ),
        n ≠ 0 ∧ Injective f ∧ 𝒯.keptToChild x z ^ n ∈ f.range := by
  have hlist : ∀ l : List (MulAction.stabilizer G x ⊕ 𝒯.Kept x),
      ∀ {H : Type} [Group H] (φ : Ext (𝒯.isInvariant_keptGraph x) →* H),
      φ (l.map (Sum.elim (fun g => incl (𝒯.isInvariant_keptGraph x) g)
        fun k => gen (𝒯.isInvariant_keptGraph x) k)).prod =
      (l.map (Sum.elim (fun g => φ (incl (𝒯.isInvariant_keptGraph x) g))
        fun k => φ (gen (𝒯.isInvariant_keptGraph x) k))).prod := fun l H _ φ => by
    rw [map_list_prod, List.map_map]
    congr 2
    funext a
    cases a <;> rfl
  constructor
  · rintro ⟨l, hl, H, n, hn, ⟨e⟩, hmem⟩
    have hw : (l.map (Sum.elim (fun g => incl (𝒯.isInvariant_keptGraph x) g)
        fun k => gen (𝒯.isInvariant_keptGraph x) k)).prod = z :=
      𝒯.keptToParent_injective hD x (by
        rw [hlist l (𝒯.keptToParent hD x), ← hl]
        simp only [keptToParent_incl, keptToParent_gen])
    refine ⟨H.subtype.comp e.symm.toMonoidHom, n, hn,
      H.subtype_injective.comp e.symm.injective, e ⟨_, hmem⟩, ?_⟩
    rw [← hw, hlist l (𝒯.keptToChild x)]
    simp only [keptToChild_incl, keptToChild_gen, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, Subgroup.coe_subtype]
  · rintro ⟨f, n, hn, hf, hmem⟩
    obtain ⟨l, hl⟩ : ∃ l : List (MulAction.stabilizer G x ⊕ 𝒯.Kept x),
        (l.map (Sum.elim (fun g => incl (𝒯.isInvariant_keptGraph x) g)
          fun k => gen (𝒯.isInvariant_keptGraph x) k)).prod = z := by
      obtain ⟨l, hl⟩ : ∃ l : List (𝒯.Kept x),
          (l.map (gen (𝒯.isInvariant_keptGraph x))).prod = inl z.left := by
        induction z.left using
          (𝒯.keptGraph x).coxeterMatrix.toCoxeterSystem.simple_induction_left with
        | one => exact ⟨[], (map_one _).symm⟩
        | mul_simple_left y v ih =>
          obtain ⟨l, hl⟩ := ih
          exact ⟨v :: l, by rw [List.map_cons, List.prod_cons, hl, map_mul]; rfl⟩
      refine ⟨l.map Sum.inr ++ [Sum.inl z.right], ?_⟩
      rw [List.map_append, List.prod_append, List.map_map,
        show (Sum.elim (fun g => incl (𝒯.isInvariant_keptGraph x) g)
          fun k => gen (𝒯.isInvariant_keptGraph x) k) ∘ Sum.inr = gen _ from rfl, hl]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Sum.elim_inl]
      exact inl_left_mul_inr_right z
    refine ⟨l, ?_, f.range, n, hn, ⟨(MonoidHom.ofInjective hf).symm⟩, ?_⟩
    · rw [← hl, hlist l (𝒯.keptToParent hD x)]
      simp only [keptToParent_incl, keptToParent_gen]
    · rw [← hl, hlist l (𝒯.keptToChild x)] at hmem
      simpa only [keptToChild_incl, keptToChild_gen] using hmem

variable {𝒯 hD}

/-- A cuspidal element lies in the vertex group. -/
theorem IsCuspidal.exists_eq {x : V} {h : Ext hD} (hh : 𝒯.IsCuspidal hD x h) :
    ∃ z, 𝒯.keptToParent hD x z = h := by
  obtain ⟨l, hl, -⟩ := hh
  refine ⟨(l.map (Sum.elim (fun g => incl (𝒯.isInvariant_keptGraph x) g)
    fun k => gen (𝒯.isInvariant_keptGraph x) k)).prod, ?_⟩
  rw [← hl, map_list_prod, List.map_map]
  congr 2
  funext a
  cases a <;> simp

/-- Conjugation in the vertex group keeps cuspidality. -/
theorem IsCuspidal.conj {x : V} {h c : Ext hD} (hh : 𝒯.IsCuspidal hD x h)
    (hc : c ∈ 𝒯.vertexGroup hD x) : 𝒯.IsCuspidal hD x (c * h * c⁻¹) := by
  obtain ⟨z, rfl⟩ := hh.exists_eq
  obtain ⟨w, rfl⟩ := (𝒯.range_keptToParent hD x).symm ▸ hc
  obtain ⟨f, n, hn, hf, q, hq⟩ := (𝒯.isCuspidal_keptToParent_iff hD).1 hh
  rw [← map_inv, ← map_mul, ← map_mul, isCuspidal_keptToParent_iff]
  refine ⟨(MulAut.conj (𝒯.keptToChild x w)).toMonoidHom.comp f, n, hn,
    (MulAut.conj _).injective.comp hf, q, ?_⟩
  simp [hq, conj_pow]

/-- Powers of cuspidal elements are cuspidal. -/
theorem IsCuspidal.zpow {x : V} {h : Ext hD} (hh : 𝒯.IsCuspidal hD x h) (k : ℤ) :
    𝒯.IsCuspidal hD x (h ^ k) := by
  obtain ⟨z, rfl⟩ := hh.exists_eq
  obtain ⟨f, n, hn, hf, q, hq⟩ := (𝒯.isCuspidal_keptToParent_iff hD).1 hh
  rw [← map_zpow, isCuspidal_keptToParent_iff]
  refine ⟨f, n, hn, hf, q ^ k, ?_⟩
  rw [map_zpow, map_zpow, hq, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

variable (𝒯 hD)

/-- An element of the vertex group with a cuspidal nonzero power is cuspidal. -/
theorem isCuspidal_of_zpow {x : V} {h : Ext hD} (hh : h ∈ 𝒯.vertexGroup hD x) {k : ℤ}
    (hk : k ≠ 0) (hc : 𝒯.IsCuspidal hD x (h ^ k)) : 𝒯.IsCuspidal hD x h := by
  obtain ⟨z, rfl⟩ := (𝒯.range_keptToParent hD x).symm ▸ hh
  rw [← map_zpow] at hc
  obtain ⟨f, n, hn, hf, q, hq⟩ := (𝒯.isCuspidal_keptToParent_iff hD).1 hc
  rw [map_zpow] at hq
  rw [isCuspidal_keptToParent_iff]
  refine ⟨f, k.natAbs * n, mul_ne_zero (Int.natAbs_ne_zero.2 hk) hn, hf, ?_⟩
  rcases Int.natAbs_eq k with e | e
  · exact ⟨q, by rw [hq, e, zpow_natCast, ← pow_mul, Int.natAbs_natCast]⟩
  · refine ⟨q⁻¹, ?_⟩
    rw [map_inv, hq, e, zpow_neg, zpow_natCast, inv_pow, inv_inv, ← pow_mul, Int.natAbs_neg,
      Int.natAbs_natCast]

/-- An element of the vertex group with an independent commuting partner there is cuspidal. -/
theorem isCuspidal_of_commute {x : V} {h q : Ext hD} (hh : h ∈ 𝒯.vertexGroup hD x)
    (hq : q ∈ 𝒯.vertexGroup hD x) (hcomm : Commute h q)
    (hind : ∀ i j : ℤ, h ^ i * q ^ j = 1 → i = 0 ∧ j = 0) : 𝒯.IsCuspidal hD x h := by
  obtain ⟨z, rfl⟩ := (𝒯.range_keptToParent hD x).symm ▸ hh
  obtain ⟨w, rfl⟩ := (𝒯.range_keptToParent hD x).symm ▸ hq
  have hzw : Commute z w := 𝒯.keptToParent_injective hD x (by
    rw [map_mul, map_mul]; exact hcomm.eq)
  obtain ⟨f, hf, hfz⟩ := hzw.exists_monoidHom_zpow fun i j e => hind i j (by
    rw [← map_zpow, ← map_zpow, ← map_mul, e, map_one])
  refine (𝒯.isCuspidal_keptToParent_iff hD).2 ⟨(𝒯.keptToChild x).comp f, 1, one_ne_zero,
    (𝒯.keptToChild_injective x).comp hf, Multiplicative.ofAdd (1, 0), ?_⟩
  simp [hfz]

/-- The reflections of a parent face at the vertex lie in the vertex group. -/
theorem gen_mem_vertexGroup {x : V} {u : F} (hu : u ∈ 𝒯.parentFaces x) :
    gen hD u ∈ 𝒯.vertexGroup hD x :=
  Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, hu, rfl⟩)

/-- The product of the reflections in two parent faces is cuspidal when the halves have two
nonadjacent common neighbours in the child. -/
theorem isCuspidal_gen_mul_gen {x : V} {k k' : K} (hk : 𝒯.kv k = x) (hk' : 𝒯.kv k' = x)
    (hkk' : k ≠ k') (hadj : ¬D.Adj (𝒯.old k) (𝒯.old k')) {a b : 𝒯.Child x} (hab : a ≠ b)
    (hab' : ¬(𝒯.childGraph x).Adj a b)
    (hka : (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) a)
    (hkb : (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k, hk⟩) b)
    (hka' : (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) a)
    (hkb' : (𝒯.childGraph x).Adj (𝒯.keptFace x ⟨k', hk'⟩) b) :
    𝒯.IsCuspidal hD x (gen hD (𝒯.old k) * gen hD (𝒯.old k')) := by
  classical
  set hx := 𝒯.isInvariant_childGraph x
  set c := 𝒯.keptFace x ⟨k, hk⟩
  set c' := 𝒯.keptFace x ⟨k', hk'⟩
  have hcc' : c ≠ c' := fun h => hkk' (Sum.inl_injective (congrArg Subtype.val h))
  have hcadj : ¬(𝒯.childGraph x).Adj c c' := fun h =>
    hadj ((𝒯.adj_old (hk.trans hk'.symm)).1 h)
  have hcomm : Commute (gen hx c * gen hx c') (gen hx a * gen hx b) :=
    ((commute_gen hx hka).mul_right (commute_gen hx hkb)).mul_left
      ((commute_gen hx hka').mul_right (commute_gen hx hkb'))
  obtain ⟨f, hf, hfz⟩ := hcomm.exists_monoidHom_zpow fun i j e => by
    have hleft : ∀ y z : 𝒯.Child x, gen hx y * gen hx z = inl
        ((𝒯.childGraph x).coxeterMatrix.toCoxeterSystem.simple y *
          (𝒯.childGraph x).coxeterMatrix.toCoxeterSystem.simple z) := fun y z =>
      (map_mul _ _ _).symm
    obtain rfl : i = 0 := by
      refine eq_zero_of_gen_mul_gen_zpow hx hcc' hcadj ?_
      rw [hleft, hleft, ← map_zpow, ← map_zpow, ← map_mul, ← map_one (inl (φ := autHom hx)),
        inl_inj] at e
      have := congrArg ((𝒯.childGraph x).coxeterRetraction {c, c'}) e
      rw [map_mul, map_zpow, map_zpow, map_mul, map_mul,
        SimpleGraph.coxeterRetraction_simple_of_mem _ (Set.mem_insert _ _),
        SimpleGraph.coxeterRetraction_simple_of_mem _ (show c' ∈ ({c, c'} : Set _) from Or.inr rfl),
        SimpleGraph.coxeterRetraction_simple_of_notMem _
          (show a ∉ ({c, c'} : Set _) by rintro (rfl | rfl); exacts [hka.ne rfl, hka'.ne rfl]),
        SimpleGraph.coxeterRetraction_simple_of_notMem _
          (show b ∉ ({c, c'} : Set _) by rintro (rfl | rfl); exacts [hkb.ne rfl, hkb'.ne rfl]),
        mul_one, one_zpow, mul_one, map_one] at this
      rw [hleft, ← map_zpow, this, map_one]
    rw [zpow_zero, one_mul] at e
    exact ⟨rfl, eq_zero_of_gen_mul_gen_zpow hx hab hab' e⟩
  have e : gen hD (𝒯.old k) * gen hD (𝒯.old k') = 𝒯.keptToParent hD x
      (gen (𝒯.isInvariant_keptGraph x) ⟨k, hk⟩ * gen (𝒯.isInvariant_keptGraph x) ⟨k', hk'⟩) := by
    simp
  rw [e, isCuspidal_keptToParent_iff]
  exact ⟨f, 1, one_ne_zero, hf, Multiplicative.ofAdd (1, 0), by simp [hfz, c, c']⟩

/-- The parent faces at a vertex are permuted by its stabiliser. -/
theorem image_parentFaces {x : V} {g : G} (hg : g • x = x) :
    (g • ·) ⁻¹' 𝒯.parentFaces x = 𝒯.parentFaces x := by
  ext u
  refine ⟨fun hu => ?_, fun hu => by simpa [hg] using 𝒯.smul_mem_parentFaces g hu⟩
  have := 𝒯.smul_mem_parentFaces g⁻¹ (u := g • u) hu
  rwa [inv_smul_smul, inv_smul_eq_iff.2 hg.symm] at this

/-- The retraction of the elements over the stabiliser of a vertex onto the vertex group. -/
def vertexRetract (x : V) :
    (MulAction.stabilizer G x).comap (rightHom : Ext hD →* G) →* Ext hD :=
  MonoidHom.mk' (fun z => ⟨D.coxeterRetraction (𝒯.parentFaces x) z.1.left, z.1.right⟩)
    fun z w => SemidirectProduct.ext
      (by
        simp only [Subgroup.coe_mul, mul_left, map_mul]
        rw [D.coxeterRetraction_autHom, 𝒯.image_parentFaces (g := z.1.right) z.2])
      (by simp)

/-- The retraction of an element. -/
theorem vertexRetract_apply {x : V} {z : Ext hD} (hz : z.right • x = x) :
    𝒯.vertexRetract hD x ⟨z, hz⟩ = ⟨D.coxeterRetraction (𝒯.parentFaces x) z.left, z.right⟩ :=
  rfl

/-- The retraction lands in the vertex group. -/
theorem vertexRetract_mem {x : V} (z : (MulAction.stabilizer G x).comap
    (rightHom : Ext hD →* G)) : 𝒯.vertexRetract hD x z ∈ 𝒯.vertexGroup hD x :=
  (𝒯.mem_vertexGroup_iff hD).2 ⟨z.2, mem_setGroup_iff_coxeterRetraction.2 (by
    change D.coxeterRetraction _ (D.coxeterRetraction _ z.1.left) =
      D.coxeterRetraction _ z.1.left
    rw [SimpleGraph.coxeterRetraction_coxeterRetraction, Set.inter_self])⟩

/-- The retraction fixes the vertex group. -/
theorem vertexRetract_eq {x : V} {z : Ext hD} (hz : z ∈ 𝒯.vertexGroup hD x) :
    𝒯.vertexRetract hD x ⟨z, ((𝒯.mem_vertexGroup_iff hD).1 hz).1⟩ = z :=
  SemidirectProduct.ext
    (mem_setGroup_iff_coxeterRetraction.1 ((𝒯.mem_vertexGroup_iff hD).1 hz).2) rfl

end Manifold3.Pattern.TreeOfPieces

end
