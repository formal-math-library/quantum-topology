import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Inclusions of subcomplexes that are trivial in homology

For subcomplexes `A ≤ B` of a simplicial set the inclusion is trivial in homology when every
relative cycle of `B` modulo `A` is a relative boundary. The notion is closed under composition,
two out of three, attaching along trivial inclusions and increasing unions. No long exact sequence
is used.

## Main definitions

* `StableMappingClass.IsHomologyTrivial`: the relative homology of a pair of subcomplexes vanishes.

## Main results

* `StableMappingClass.IsHomologyTrivial.attach`: attaching along trivial inclusions.
* `StableMappingClass.IsHomologyTrivial.chain`: increasing unions of trivial inclusions.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace StableMappingClass

variable (k : Type u) [CommRing k]

/-- The chains of a simplicial set in one degree: finite combinations of its simplices. -/
abbrev Chains (K : SSet.{u}) (n : ℕ) : Type u := K _⦋n⦌ →₀ k

variable {k} {K P : SSet.{u}}

/-- The boundary of chains, the alternating sum of the faces. -/
noncomputable def chainBoundary (n : ℕ) : Chains k K (n + 1) →ₗ[k] Chains k K n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lmapDomain k k (K.δ i : _ → _)

/-- The map of chains given by a map of simplicial sets. -/
noncomputable def chainMap (f : P ⟶ K) (n : ℕ) : Chains k P n →ₗ[k] Chains k K n :=
  Finsupp.lmapDomain k k (f.app (op ⦋n⦌) : _ → _)

/-- The boundary of a boundary vanishes. -/
theorem chainBoundary_chainBoundary (n : ℕ) (c : Chains k K (n + 2)) :
    chainBoundary n (chainBoundary (n + 1) c) = 0 := by
  let X : SimplicialObject (ModuleCat.{u} k) :=
    ((SimplicialObject.whiskering _ _).obj (ModuleCat.free k)).obj K
  have h := congrArg (fun f => ModuleCat.Hom.hom f)
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared X n)
  have e : ∀ m, (AlgebraicTopology.AlternatingFaceMapComplex.objD X m).hom
      = chainBoundary (k := k) (K := K) m := fun m => by
    simp only [AlgebraicTopology.AlternatingFaceMapComplex.objD, ModuleCat.hom_sum,
      ModuleCat.hom_zsmul]
    rfl
  have h' := LinearMap.congr_fun h c
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero] at h'
  change (AlgebraicTopology.AlternatingFaceMapComplex.objD X n).hom
    ((AlgebraicTopology.AlternatingFaceMapComplex.objD X (n + 1)).hom c) = 0 at h'
  rwa [e, e] at h'

/-- Maps of simplicial sets commute with boundaries. -/
theorem chainMap_chainBoundary (f : P ⟶ K) (n : ℕ) (c : Chains k P (n + 1)) :
    chainMap f n (chainBoundary n c) = chainBoundary n (chainMap f (n + 1) c) := by
  simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  simp only [chainMap, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  congr 1
  ext x
  exact (NatTrans.naturality_apply f (SimplexCategory.δ i).op x)

/-- The chains supported on a subcomplex. -/
abbrev supp (A : K.Subcomplex) (n : ℕ) : Submodule k (Chains k K n) :=
  Finsupp.supported k k (A.obj (op ⦋n⦌))

/-- A subcomplex is closed under boundaries. -/
theorem chainBoundary_mem {A : K.Subcomplex} {n : ℕ} {c : Chains k K (n + 1)}
    (hc : c ∈ supp A (n + 1)) : chainBoundary n c ∈ supp A n := by
  simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  intro x hx
  classical
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
  exact A.map _ (hc hy)

/-- Being a cycle modulo a subcomplex; every chain of degree zero is one. -/
def IsRelCycle (A : K.Subcomplex) : ∀ {n : ℕ}, Chains k K n → Prop
  | 0, _ => True
  | n + 1, c => chainBoundary n c ∈ supp A n

/-- A chain on the subcomplex is a relative cycle. -/
theorem isRelCycle_of_mem {A : K.Subcomplex} {n : ℕ} {c : Chains k K n} (hc : c ∈ supp A n) :
    IsRelCycle A c := by
  cases n with
  | zero => trivial
  | succ n => exact chainBoundary_mem hc

/-- Relative cycles are cycles modulo every larger subcomplex. -/
theorem IsRelCycle.mono {A B : K.Subcomplex} (h : A ≤ B) {n : ℕ} {c : Chains k K n}
    (hc : IsRelCycle A c) : IsRelCycle B c := by
  cases n with
  | zero => trivial
  | succ n => exact Finsupp.supported_mono (h _) hc

/-- The difference of two relative cycles is one. -/
theorem IsRelCycle.sub {A : K.Subcomplex} {n : ℕ} {c c' : Chains k K n}
    (hc : IsRelCycle A c) (hc' : IsRelCycle A c') : IsRelCycle A (c - c') := by
  cases n with
  | zero => trivial
  | succ n =>
    simp only [IsRelCycle, map_sub]
    exact Submodule.sub_mem _ hc hc'

/-- Boundaries are relative cycles. -/
theorem isRelCycle_chainBoundary (A : K.Subcomplex) {n : ℕ} (e : Chains k K (n + 1)) :
    IsRelCycle A (chainBoundary n e) := by
  cases n with
  | zero => trivial
  | succ n =>
    simp only [IsRelCycle, chainBoundary_chainBoundary]
    exact Submodule.zero_mem _

/-- The relative homology of `B` modulo `A` vanishes in every degree. -/
def IsHomologyTrivial (k : Type u) [CommRing k] {K : SSet.{u}} (A B : K.Subcomplex) : Prop :=
  A ≤ B ∧ ∀ n, ∀ c : Chains k K n, c ∈ supp B n → IsRelCycle A c →
    ∃ e ∈ supp B (n + 1), c - chainBoundary n e ∈ supp A n

namespace IsHomologyTrivial

variable {A B C : K.Subcomplex}

/-- The identity inclusion is trivial in homology. -/
theorem refl (A : K.Subcomplex) : IsHomologyTrivial k A A :=
  ⟨le_rfl, fun _ c hc _ => ⟨0, Submodule.zero_mem _, by simpa using hc⟩⟩

/-- Composites of trivial inclusions are trivial. -/
theorem trans (h : IsHomologyTrivial k A B) (h' : IsHomologyTrivial k B C) :
    IsHomologyTrivial k A C := by
  refine ⟨h.1.trans h'.1, fun n c hc hd => ?_⟩
  obtain ⟨e, he, hce⟩ := h'.2 n c hc (hd.mono h.1)
  obtain ⟨f, hf, hcf⟩ := h.2 n _ hce (hd.sub (isRelCycle_chainBoundary A e))
  refine ⟨e + f, Submodule.add_mem _ he (Finsupp.supported_mono (h'.1 _) hf), ?_⟩
  rwa [map_add, sub_add_eq_sub_sub]

/-- Two out of three: an inclusion after a trivial one. -/
theorem of_left (h : IsHomologyTrivial k A B) (h' : IsHomologyTrivial k A C) (hBC : B ≤ C) :
    IsHomologyTrivial k B C := by
  refine ⟨hBC, fun n c hc hd => ?_⟩
  cases n with
  | zero =>
    obtain ⟨e, he, hce⟩ := h'.2 0 c hc trivial
    exact ⟨e, he, Finsupp.supported_mono (h.1 _) hce⟩
  | succ n =>
    obtain ⟨g, hg, hdg⟩ := h.2 n _ hd (isRelCycle_chainBoundary A c)
    obtain ⟨e, he, hce⟩ := h'.2 (n + 1) (c - g)
      (Submodule.sub_mem _ hc (Finsupp.supported_mono (hBC _) hg))
      (by simpa only [IsRelCycle, map_sub] using hdg)
    refine ⟨e, he, ?_⟩
    have := Submodule.add_mem _ (Finsupp.supported_mono (h.1 _) hce) hg
    rwa [show c - g - chainBoundary (n + 1) e + g = c - chainBoundary (n + 1) e by abel] at this

/-- Excision: a subcomplex may be added to both members of a trivial inclusion. -/
theorem union (h : IsHomologyTrivial k (A ⊓ C) C) : IsHomologyTrivial k A (A ⊔ C) := by
  refine ⟨le_sup_left, fun n c hc hd => ?_⟩
  have hsup : (supp (A ⊔ C) n : Submodule k (Chains k K n)) = supp A n ⊔ supp C n :=
    Finsupp.supported_union _ _
  obtain ⟨a, ha, c', hc', rfl⟩ := Submodule.mem_sup.1 (hsup ▸ hc)
  have hd' : IsRelCycle (A ⊓ C) c' := by
    cases n with
    | zero => trivial
    | succ n =>
      intro x hx
      refine ⟨?_, chainBoundary_mem hc' hx⟩
      have : chainBoundary n c' ∈ supp A n := by
        rw [show c' = a + c' - a by abel, map_sub]
        exact Submodule.sub_mem _ hd (chainBoundary_mem ha)
      exact this hx
  obtain ⟨e, he, hce⟩ := h.2 n c' hc' hd'
  refine ⟨e, Finsupp.supported_mono ((le_sup_right : C ≤ A ⊔ C) _) he, ?_⟩
  rw [add_sub_assoc]
  exact Submodule.add_mem _ ha (Finsupp.supported_mono ((inf_le_left : A ⊓ C ≤ A) _) hce)

/-- A chain is a relative cycle when its image under a map injective off the preimage is one, and
likewise for being supported on the preimage. -/
theorem mem_supp_preimage_of_chainMap_mem {φ : P ⟶ K} {n : ℕ}
    (hinj : ∀ z z' : P _⦋n⦌, φ.app _ z ∉ A.obj _ → φ.app _ z = φ.app _ z' → z = z')
    {c : Chains k P n} (hc : chainMap φ n c ∈ supp A n) : c ∈ supp (A.preimage φ) n := by
  classical
  intro z hz
  by_contra hzA
  have hval : (Finsupp.mapDomain (φ.app (op ⦋n⦌) : _ → _) c) (φ.app _ z) = c z := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    refine (Finset.sum_eq_single z ?_ ?_).trans Finsupp.single_eq_same
    · intro z' _ hne
      exact Finsupp.single_eq_of_ne fun e => hne (hinj z z' hzA e).symm
    · intro h
      exact absurd hz h
  exact hzA (hc (Finsupp.mem_support_iff.2 (hval ▸ Finsupp.mem_support_iff.1 hz)))

/-- Attaching one piece along a trivial inclusion. -/
theorem attach_one (hAB : A ≤ B) (φ : P ⟶ K) (hφ : ∀ l z, φ.app l z ∈ B.obj l)
    (hcover : ∀ l x, x ∈ B.obj l → x ∈ A.obj l ∨ ∃ z, φ.app l z = x)
    (hinj : ∀ l (z z' : P.obj l), φ.app l z ∉ A.obj l → φ.app l z = φ.app l z' → z = z')
    (h : IsHomologyTrivial k (A.preimage φ) ⊤) : IsHomologyTrivial k A B := by
  classical
  refine ⟨hAB, fun n c hc hd => ?_⟩
  have hsplit : c ∈ (supp A n ⊔ LinearMap.range (chainMap φ n) : Submodule k (Chains k K n)) := by
    rw [← Finsupp.sum_single c]
    refine Submodule.sum_mem _ fun x hx => ?_
    rcases hcover _ x (hc hx) with hxA | ⟨z, rfl⟩
    · exact Submodule.mem_sup_left (Finsupp.single_mem_supported k _ hxA)
    · exact Submodule.mem_sup_right
        ⟨Finsupp.single z (c _), Finsupp.mapDomain_single⟩
  obtain ⟨a, ha, _, ⟨c', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hsplit
  have hd' : IsRelCycle (A.preimage φ) c' := by
    cases n with
    | zero => trivial
    | succ n =>
      refine mem_supp_preimage_of_chainMap_mem (hinj _) ?_
      rw [chainMap_chainBoundary,
        show chainMap φ (n + 1) c' = a + chainMap φ (n + 1) c' - a by abel, map_sub]
      exact Submodule.sub_mem _ hd (chainBoundary_mem ha)
  obtain ⟨e, -, hce⟩ := h.2 n c' (fun _ _ => trivial) hd'
  refine ⟨chainMap φ (n + 1) e, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact hφ _ z
  · rw [← chainMap_chainBoundary, add_sub_assoc, ← map_sub]
    refine Submodule.add_mem _ ha fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact hce hz

/-- A union of subcomplexes, each trivial over a common one, whose finite partial unions exhaust
the larger subcomplex. -/
theorem of_exhaust {ι : Type*} (hAB : A ≤ B) (S : ι → K.Subcomplex) (hS : ∀ i, S i ≤ B)
    (h : ∀ i, IsHomologyTrivial k A (S i))
    (hex : ∀ n (s : Finset (K _⦋n⦌)), ↑s ⊆ B.obj (op ⦋n⦌) → ∃ i, ↑s ⊆ (S i).obj (op ⦋n⦌)) :
    IsHomologyTrivial k A B := by
  refine ⟨hAB, fun n c hc hd => ?_⟩
  obtain ⟨i, hi⟩ := hex n c.support hc
  obtain ⟨e, he, hce⟩ := (h i).2 n c hi hd
  exact ⟨e, Finsupp.supported_mono (hS i _) he, hce⟩

/-- Attaching a family of pieces, injective off the smaller subcomplex jointly, along trivial
inclusions. -/
theorem attach {ι : Type*} {Q : ι → SSet.{u}} (hAB : A ≤ B) (φ : ∀ i, Q i ⟶ K)
    (hφ : ∀ i l z, (φ i).app l z ∈ B.obj l)
    (hcover : ∀ l x, x ∈ B.obj l → x ∈ A.obj l ∨ ∃ i z, (φ i).app l z = x)
    (hinj : ∀ l i (z : (Q i).obj l) i' (z' : (Q i').obj l), (φ i).app l z ∉ A.obj l →
      (φ i).app l z = (φ i').app l z' → (⟨i, z⟩ : Σ j, (Q j).obj l) = ⟨i', z'⟩)
    (h : ∀ i, IsHomologyTrivial k (A.preimage (φ i)) ⊤) : IsHomologyTrivial k A B := by
  classical
  let S : Finset ι → K.Subcomplex := fun s => A ⊔ s.sup fun i => SSet.Subcomplex.range (φ i)
  have mem_sup : ∀ (s : Finset ι) l (x : K.obj l),
      x ∈ (s.sup fun i => SSet.Subcomplex.range (φ i)).obj l ↔ ∃ i ∈ s, ∃ z, (φ i).app l z = x := by
    intro s l x
    induction s using Finset.induction with
    | empty => simp
    | insert i s _ ih =>
      rw [Finset.sup_insert, Finset.exists_mem_insert, ← ih]
      rfl
  refine of_exhaust hAB S (fun s => sup_le hAB (Finset.sup_le fun i _ => ?_)) (fun s => ?_)
    fun n t ht => ?_
  · rintro l _ ⟨z, rfl⟩
    exact hφ i l z
  · induction s using Finset.induction with
    | empty => simpa [S] using refl (k := k) A
    | insert i s hi ih =>
      refine ih.trans ?_
      have hpre : (S s).preimage (φ i) = A.preimage (φ i) := by
        ext l z
        refine ⟨fun hz => ?_, fun hz => Or.inl hz⟩
        rcases hz with hz | hz
        · exact hz
        · obtain ⟨j, hj, z', e⟩ := (mem_sup s l _).1 hz
          by_contra hzA
          obtain rfl : i = j := congrArg Sigma.fst (hinj l i z j z' hzA e.symm)
          exact hi hj
      refine attach_one (sup_le_sup_left (Finset.sup_mono (Finset.subset_insert i s)) A) (φ i)
        (fun l z => Or.inr ((mem_sup _ l _).2 ⟨i, Finset.mem_insert_self i s, z, rfl⟩)) ?_ ?_
        (hpre.symm ▸ h i)
      · rintro l x (hx | hx)
        · exact Or.inl (Or.inl hx)
        · obtain ⟨j, hj, z, rfl⟩ := (mem_sup _ l x).1 hx
          rcases Finset.mem_insert.1 hj with rfl | hj
          · exact Or.inr ⟨z, rfl⟩
          · exact Or.inl (Or.inr ((mem_sup s l _).2 ⟨j, hj, z, rfl⟩))
      · intro l z z' hz e
        exact eq_of_heq (Sigma.mk.inj_iff.1 (hinj l i z i z' (fun hA => hz (Or.inl hA)) e)).2
  · induction t using Finset.induction with
    | empty => exact ⟨∅, by simp⟩
    | insert x t _ ih =>
      simp only [Finset.coe_insert, Set.insert_subset_iff] at ht
      obtain ⟨s, hs⟩ := ih ht.2
      have grow : ∀ s', s ⊆ s' → (S s).obj (op ⦋n⦌) ⊆ (S s').obj (op ⦋n⦌) := fun s' hss' =>
        (sup_le_sup_left (Finset.sup_mono hss') A : S s ≤ S s') _
      rcases hcover _ x ht.1 with hx | ⟨i, z, rfl⟩
      · refine ⟨s, ?_⟩
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨Or.inl hx, hs⟩
      · refine ⟨insert i s, ?_⟩
        simp only [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨Or.inr ((mem_sup _ _ _).2 ⟨i, Finset.mem_insert_self i s, z, rfl⟩),
          hs.trans (grow _ (Finset.subset_insert i s))⟩

/-- Increasing unions of trivial inclusions are trivial. -/
theorem chain (S : ℕ → K.Subcomplex) (hmono : ∀ m, S m ≤ S (m + 1))
    (hcov : ∀ l (x : K.obj l), ∃ m, x ∈ (S m).obj l)
    (h : ∀ m, IsHomologyTrivial k (S m) (S (m + 1))) : IsHomologyTrivial k (S 0) ⊤ := by
  classical
  refine of_exhaust le_top S (fun _ => le_top) (fun m => ?_) fun n s _ => ?_
  · induction m with
    | zero => exact refl _
    | succ m ih => exact ih.trans (h m)
  · choose N hN using hcov (op ⦋n⦌)
    exact ⟨s.sup N, fun x hx =>
      (monotone_nat_of_le_succ hmono (Finset.le_sup hx) : S (N x) ≤ _) _ (hN x)⟩

end IsHomologyTrivial

end StableMappingClass
