/-
Restriction to a subgroup of finite index is injective on rational cohomology.
-/
import Canon.Lemmas.StableMappingClass.Kappa.BoundaryTransfer
import Canon.Lemmas.StableMappingClass.Kappa.Comparison
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Restriction to a subgroup of finite index

A section of the cosets cuts a tuple of group elements, coset by coset, into tuples of the
subgroup.  The sum over the cosets is an equivariant chain map with augmentation the index, hence
homotopic to the index.  So a class that restricts to zero is killed by the index.

## Main results

* `StableMappingClass.ListBar.boundary_transferChain`: the transfer is a chain map.
* `StableMappingClass.map_injective_of_finiteIndex`: an injective homomorphism with image of
  finite index is injective on cohomology if the index is invertible.
-/

open Finsupp groupCohomology CategoryTheory

universe u

noncomputable section

namespace StableMappingClass

variable {k G : Type u} [Group G] (S : Subgroup G)

/-- The element of the subgroup by which a group element moves the representatives of a coset and
of its preimage. -/
def cosetStep (c : G ⧸ S) (g : G) : G := c.out⁻¹ * g * (g⁻¹ • c).out

/-- The step is in the subgroup. -/
theorem cosetStep_mem (c : G ⧸ S) (g : G) : cosetStep S c g ∈ S := by
  rw [cosetStep, mul_assoc]
  refine QuotientGroup.eq.1 ?_
  rw [QuotientGroup.out_eq', ← smul_eq_mul g, ← MulAction.Quotient.smul_mk,
    QuotientGroup.out_eq', smul_inv_smul]

/-- The step of a product. -/
theorem cosetStep_mul (c : G ⧸ S) (g h : G) :
    cosetStep S c (g * h) = cosetStep S c g * cosetStep S (g⁻¹ • c) h := by
  simp [cosetStep, mul_inv_rev, mul_smul, mul_assoc]

/-- The step of one. -/
@[simp]
theorem cosetStep_one (c : G ⧸ S) : cosetStep S c 1 = 1 := by
  simp [cosetStep]

/-- The tuple of the subgroup cut out of a tuple of the group by a coset. -/
def cosetTrace : G ⧸ S → List G → List G
  | _, [] => []
  | c, g :: w => cosetStep S c g :: cosetTrace (g⁻¹ • c) w

/-- The trace consists of elements of the subgroup. -/
theorem mem_of_mem_cosetTrace {c : G ⧸ S} {w : List G} {g : G} (h : g ∈ cosetTrace S c w) :
    g ∈ S := by
  induction w generalizing c with
  | nil => simp [cosetTrace] at h
  | cons a w ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact cosetStep_mem S c a
    · exact ih h

/-- The trace keeps the length. -/
@[simp]
theorem length_cosetTrace (c : G ⧸ S) (w : List G) : (cosetTrace S c w).length = w.length := by
  induction w generalizing c with
  | nil => rfl
  | cons g w ih => simp [cosetTrace, ih]

/-- The trace of a basis element of the bar resolution. -/
def tracePair (c : G ⧸ S) (b : G × List G) : G × List G :=
  (cosetStep S c b.1, cosetTrace S (b.1⁻¹ • c) b.2)

namespace ListBar

variable [CommRing k]

/-- The trace commutes with the boundary of a generator. -/
theorem mapDomain_tracePair_faces (c : G ⧸ S) (w : List G) :
    mapDomain (tracePair S c) (faces (k := k) w) = faces (cosetTrace S c w) := by
  induction w generalizing c with
  | nil => simp [faces, cosetTrace]
  | cons g w ih =>
    have hcone : ∀ v : Chain k G, mapDomain (tracePair S c) (cone (translate g v)) =
        cone (translate (cosetStep S c g) (mapDomain (tracePair S (g⁻¹ • c)) v)) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [mapDomain_add, hv, hv']
      | single b r =>
        obtain ⟨γ, u⟩ := b
        simp [mapDomain_single, tracePair, cosetTrace, cosetStep_mul, mul_smul]
    have hnil : (cosetTrace S (g⁻¹ • c) w = []) ↔ w = [] := by
      cases w <;> simp [cosetTrace]
    simp only [faces, cosetTrace, ← lmapDomain_apply k k (tracePair S c), map_sub, apply_ite
      (lmapDomain k k (tracePair S c)), map_zero, hnil]
    simp only [lmapDomain_apply, hcone, ih]
    simp [mapDomain_single, tracePair, base, cosetTrace]

variable [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The transfer chain of a list: the traces translated by the representatives. -/
def transferChain (w : List G) : Chain k G := ∑ c : G ⧸ S, single (c.out, cosetTrace S c w) 1

/-- The transfer is a chain map. -/
theorem boundary_transferChain (w : List G) :
    boundary (transferChain (k := k) S w) = extendEquivariant (transferChain S) (faces w) := by
  have key : ∀ v : Chain k G, extendEquivariant (transferChain S) v =
      ∑ c : G ⧸ S, translate c.out (mapDomain (tracePair S c) v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp [mapDomain_add, hv, hv', Finset.sum_add_distrib]
    | single b r =>
      obtain ⟨γ, u⟩ := b
      simp only [extendEquivariant_single, transferChain, map_sum, translate_single,
        Finset.smul_sum, smul_single_one, mapDomain_single]
      refine Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun c => ?_
      simp [tracePair, cosetStep, MulAction.toPerm_apply, ← mul_assoc]
  rw [key]
  simp [transferChain, mapDomain_tracePair_faces]

/-- The augmentation of the transfer is the index. -/
theorem aug_transferChain (w : List G) :
    aug (transferChain (k := k) S w) = if w = [] then (S.index : k) else 0 := by
  have hnil : ∀ c, (cosetTrace S c w = []) ↔ w = [] := fun c => by
    cases w <;> simp [cosetTrace]
  simp only [transferChain, map_sum, aug_single, hnil, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  split_ifs <;> simp

end ListBar

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The values of a restricted cocycle. -/
theorem iCocycles_restrict {H : Type u} [CommRing k] [Group H] (ψ : H →* G) {n : ℕ}
    (z : cocycles (Rep.trivial k G k) n) (x : Fin n → H) :
    iCocycles (Rep.trivial k H k) n (cocyclesMap ψ (𝟙 _) n z) x =
      iCocycles (Rep.trivial k G k) n z (ψ ∘ x) :=
  congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (cochainsMap (A := Rep.trivial k G k) (B := Rep.trivial k H k) ψ (𝟙 _)) n) z) x

open ListBar in
/-- **Restriction to finite index**: an injective homomorphism with image of finite index whose
index is invertible in the coefficients is injective on cohomology. -/
theorem map_injective_of_finiteIndex [CommRing k] {H : Type u} [Group H] (ψ : H →* G)
    (hψ : Function.Injective ψ) [ψ.range.FiniteIndex] (hi : IsUnit (ψ.range.index : k)) (n : ℕ) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k H k) ψ (𝟙 _) n) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  induction a using groupCohomology_induction_on with
  | h z =>
  replace ha : π (Rep.trivial k H k) n (cocyclesMap ψ (𝟙 _) n z) = 0 :=
    (ConcreteCategory.congr_hom (π_map (A := Rep.trivial k G k) (B := Rep.trivial k H k)
      ψ (𝟙 _) n) z).symm.trans ha
  set f := iCocycles (Rep.trivial k G k) n z with hf
  set S := ψ.range with hS
  set T := fun x : Fin n → G => evalList (listCochain f) (transferChain S (List.ofFn x)) with hT
  have hd := d_evalList_chainMap (boundary_transferChain (k := k) S) (TrivialCup.d_iCocycles z)
  obtain ⟨zH, hzH, hzπ⟩ : ∃ zH : cocycles (Rep.trivial k H k) n,
      (∀ y, iCocycles (Rep.trivial k H k) n zH y = f (ψ ∘ y)) ∧
        π (Rep.trivial k H k) n zH = 0 :=
    ⟨_, iCocycles_restrict ψ z, ha⟩
  have hzero : π (Rep.trivial k G k) n (cocyclesMk (A := Rep.trivial k G k) T hd) = 0 := by
    cases n with
    | zero =>
      obtain ⟨h, rfl⟩ := (TrivialCup.π_eq_zero_iff _).1 hzπ
      have hf0 : ∀ x : Fin 0 → G, f x = 0 := fun x => by
        rw [Subsingleton.elim x (ψ ∘ default), ← hzH]
        refine congrFun ((ConcreteCategory.congr_hom ((inhomogeneousCochains
          (Rep.trivial k H k)).toCycles_i ((ComplexShape.up ℕ).prev 0) 0) h).trans (?_ :
            _ = (0 : (Fin 0 → H) → k))) default
        rw [HomologicalComplex.shape _ _ _ (by simp)]
        rfl
      rw [show cocyclesMk (A := Rep.trivial k G k) T hd = 0 from ?_, map_zero]
      apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      rw [iCocycles_mk, map_zero]
      funext x
      simp [hT, transferChain, listCochain, hf0]
      rfl
    | succ m =>
      rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ] at hzπ
      obtain ⟨h, rfl⟩ := hzπ
      have hh' : ∀ y : Fin (m + 1) → H,
          inhomogeneousCochains.d (Rep.trivial k H k) m h y = f (ψ ∘ y) := fun y => by
        rw [← hzH]
        refine (congrFun ?_ y).symm
        refine (ConcreteCategory.congr_hom ((inhomogeneousCochains
          (Rep.trivial k H k)).toCycles_i m (m + 1)) h).trans ?_
        rw [inhomogeneousCochains.d_def]
      set e := Function.extend (fun y : Fin m → H => ψ ∘ y) h 0 with he
      have hcomp : ∀ y : Fin m → H, e (ψ ∘ y) = h y := fun y =>
        (hψ.comp_left.extend_apply h 0 y :)
      refine (π_eq_of_sub_eq_d (w' := 0)
        (fun y => evalList (listCochain e) (transferChain S (List.ofFn y))) ?_).trans (map_zero _)
      rw [iCocycles_mk, map_zero, sub_zero]
      funext x
      rw [← evalList_faces_ofFn (fun w => evalList (listCochain e) (transferChain S w)) x,
        ← evalList_extendEquivariant, ← boundary_transferChain, boundary,
        evalList_extendEquivariant]
      simp only [hT, evalList_faces_listCochain, transferChain, map_sum, evalList_single, one_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hlen : (cosetTrace S c (List.ofFn x)).length = m + 1 := by simp
      choose y hy using fun i : Fin (m + 1) =>
        MonoidHom.mem_range.1 (mem_of_mem_cosetTrace S (c := c) (w := List.ofFn x)
          (List.get_mem _ (i.cast hlen.symm)))
      rw [listCochain, listCochain, dif_pos hlen, dif_pos hlen]
      rw [show (fun i => (cosetTrace S c (List.ofFn x)).get (i.cast hlen.symm)) = ψ ∘ y from
        funext fun i => (hy i).symm, ← hh' y, ← congrFun (d_comp_hom ψ e) y]
      simp only [hcomp]
  have hsmul : π (Rep.trivial k G k) n (cocyclesMk (A := Rep.trivial k G k) T hd) =
      π (Rep.trivial k G k) n ((S.index : k) • z) := by
    refine π_eq_of_chainMap
      (D := fun w => transferChain S w - single (1, w) (S.index : k)) (fun w => ?_) (fun w => ?_)
      (TrivialCup.d_iCocycles z) fun x => ?_
    · rw [map_sub, boundary_transferChain, boundary_single, translate_one]
      have hid : ∀ c : Chain k G,
          extendEquivariant (fun w => single (1, w) (S.index : k)) c = (S.index : k) • c :=
        fun c => by
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add c d hc hd => simp [hc, hd]
          | single b r => obtain ⟨γ, w⟩ := b; simp [mul_comm]
      rw [← hid]
      simp only [extendEquivariant, linearCombination_apply, ← Finsupp.sum_sub, map_sub, smul_sub]
    · rw [map_sub, aug_transferChain, aug_single, sub_self]
    · rw [iCocycles_mk, map_smul, map_sub, evalList_single, Pi.smul_apply, smul_eq_mul, hT]
      simp [hf]
  rw [hzero, map_smul, eq_comm] at hsmul
  exact (hi.smul_eq_zero).1 hsmul

/-- In characteristic zero an injective homomorphism with image of finite index is injective on
cohomology. -/
theorem map_injective_of_charZero {k : Type u} [Field k] [CharZero k] {H : Type u} [Group H]
    (ψ : H →* G) (hψ : Function.Injective ψ) [ψ.range.FiniteIndex] (n : ℕ) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k H k) ψ (𝟙 _) n) :=
  map_injective_of_finiteIndex ψ hψ
    (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero).isUnit n

end StableMappingClass
