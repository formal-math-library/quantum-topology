/-
Listed presentations of the small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallEnds
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Generators
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Marks

/-!
# Models of small vertices

The group `⟨a, t | t a t⁻¹ a⟩` with the end marked by `a` and `t t` is a Klein vertex,
`ℤ² × ⟨r | r²⟩` with the end marked by the lattice is a mirrored cusp, and `⟨u, r | r², [r, u²]⟩`
with the end marked by `u u` and the reflections `r`, `u r u⁻¹` is a Moebius vertex.  So these
presentations serve as codes of the small vertices.

## Main definitions

* `LowDimensionalTopology.Fibred.kleinPresentation`, `LowDimensionalTopology.Fibred.cuspPresentation`,
  `LowDimensionalTopology.Fibred.moebiusPresentation`.

## Main results

* `LowDimensionalTopology.Fibred.exists_isKleinVertex_listed`,
  `LowDimensionalTopology.Fibred.exists_isMirroredCusp_listed`,
  `LowDimensionalTopology.Fibred.exists_isMoebiusVertex_listed`.

This file contains lemmas and auxiliary definitions only.
-/

open LowDimensionalTopology LowDimensionalTopology.GraphSystems DihedralGroup Multiplicative
open NormalSurfaces.Conjugacy

namespace LowDimensionalTopology.Fibred

section Criterion

variable {G : Type*} [Group G] {E : Subgroup G} {t : G}

/-- A subgroup kept by an outside element with square inside, which with it catches every
generator, has index two. -/
theorem index_eq_two_of_closure {S : Set G} (hS : Subgroup.closure S = ⊤) (ht : t ∉ E)
    (ht2 : t * t ∈ E) (hconj : ∀ z ∈ E, t * z * t⁻¹ ∈ E)
    (hgen : ∀ s ∈ S, s ∈ E ∨ s * t⁻¹ ∈ E) : E.index = 2 := by
  have h : ∀ x, x ∈ E ∨ x * t⁻¹ ∈ E := fun x => by
    have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact hgen x hx
    | one => exact Or.inl (one_mem _)
    | mul x y _ _ ihx ihy =>
      rcases ihx with hx | hx <;> rcases ihy with hy | hy
      · exact Or.inl (mul_mem hx hy)
      · exact Or.inr (by rw [mul_assoc]; exact mul_mem hx hy)
      · refine Or.inr ?_
        rw [show x * y * t⁻¹ = x * t⁻¹ * (t * y * t⁻¹) by group]
        exact mul_mem hx (hconj y hy)
      · refine Or.inl ?_
        rw [show x * y = x * t⁻¹ * (t * (y * t⁻¹) * t⁻¹) * (t * t) by group]
        exact mul_mem (mul_mem hx (hconj _ hy)) ht2
    | inv x _ ih =>
      rcases ih with hx | hx
      · exact Or.inl (inv_mem hx)
      · refine Or.inr ?_
        rw [show x⁻¹ * t⁻¹ = (t * t)⁻¹ * (t * (x * t⁻¹)⁻¹ * t⁻¹) by group]
        exact mul_mem (inv_mem ht2) (hconj _ (inv_mem hx))
  refine Subgroup.index_eq_two_iff.2 ⟨t⁻¹, fun b => ?_⟩
  rcases h b with hb | hb
  · exact Or.inr ⟨hb, fun h' => ht (inv_mem_iff.1 ((E.mul_mem_cancel_left hb).1 h'))⟩
  · exact Or.inl ⟨hb, fun h' => ht (inv_mem_iff.1 ((E.mul_mem_cancel_left h').1 hb))⟩

end Criterion

/-- The group of a Klein vertex: `t` inverts `a`. -/
def kleinPresentation : Presentation :=
  (2, [[(1, true), (0, true), (1, false), (0, true)]])

/-- The group of a mirrored cusp: a lattice and a central involution. -/
def cuspPresentation : Presentation :=
  (3, [[(0, true), (1, true), (0, false), (1, false)], [(2, true), (2, true)],
    [(2, true), (0, true), (2, false), (0, false)], [(2, true), (1, true), (2, false), (1, false)]])

/-- The group of a Moebius vertex: an involution that commutes with a square. -/
def moebiusPresentation : Presentation :=
  (2, [[(1, true), (1, true)],
    [(1, true), (0, true), (0, true), (1, false), (0, false), (0, false)]])

/-- **The Klein model is a Klein vertex.** -/
theorem exists_isKleinVertex_listed :
    ∃ ι : TorusEnd →* listedGroup kleinPresentation,
      ι firstVec = listedVal kleinPresentation [(0, true)] ∧
      ι secondVec =
        listedVal kleinPresentation [(1, true)] * listedVal kleinPresentation [(1, true)] ∧
      IsKleinVertex ι.range (listedVal kleinPresentation [(0, true)])
        (listedVal kleinPresentation [(1, true)]) := by
  set a : listedGroup kleinPresentation := listedVal kleinPresentation [(0, true)] with ha
  set t : listedGroup kleinPresentation := listedVal kleinPresentation [(1, true)] with htdef
  have hrel : t * a * t⁻¹ = a⁻¹ := by
    have h := Sol.eval_gen_relator (P := kleinPresentation)
      (r := [(1, true), (0, true), (1, false), (0, true)]) (List.mem_singleton_self _)
    simp only [Sol.eval_cons, Sol.eval_nil, cond_true, cond_false, mul_one] at h
    exact mul_eq_one_iff_eq_inv.1 (by rw [← h]; simp [Sol.gen, ← ha, ← htdef, mul_assoc])
  have hcomm : Commute a (t * t) := by
    have e : t * t * a * (t * t)⁻¹ = a := by
      calc t * t * a * (t * t)⁻¹ = t * (t * a * t⁻¹) * t⁻¹ := by group
        _ = t * a⁻¹ * t⁻¹ := by rw [hrel]
        _ = (t * a * t⁻¹)⁻¹ := by group
        _ = a := by rw [hrel, inv_inv]
    exact (mul_inv_eq_iff_eq_mul.1 e).symm
  obtain ⟨ι, hι, -⟩ := existsUnique_torusMark hcomm
  obtain ⟨hι0, hι1⟩ : ι firstVec = a ∧ ι secondVec = t * t := hι
  obtain ⟨π, hπ⟩ := Sol.exists_hom_of_eval (P := kleinPresentation)
    (fun k => if k = 0 then ((1, r 1) : AnnulusEnd) else if k = 1 then (ofAdd 1, sr 0) else 1)
    (fun k hk => by
      have hk : 2 ≤ k := hk
      rw [if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega)])
    (by simp [kleinPresentation, Prod.ext_iff])
  have hπa : π a = (1, r 1) := hπ 0
  have hπt : π t = (ofAdd 1, sr 0) := hπ 1
  have hval : ∀ m n : ℤ, π (a ^ m * (t * t) ^ n) = (ofAdd (2 * n), r (m : ZMod 0)) := fun m n => by
    simp [hπa, hπt, ← ofAdd_add, ← ofAdd_zsmul, mul_comm]
  have hnot : t ∉ ι.range := fun ⟨x, hx⟩ => by
    rw [torusEnd_eq x, _root_.map_mul, map_zpow, map_zpow, hι0, hι1] at hx
    have h := hval (x.toAdd 0) (x.toAdd 1)
    rw [hx, hπt] at h
    exact nomatch (congrArg Prod.snd h : (sr 0 : DihedralGroup 0) = r _)
  have hinj : Function.Injective ι := by
    refine (injective_iff_map_eq_one ι).2 fun x hx => ?_
    rw [torusEnd_eq x, _root_.map_mul, map_zpow, map_zpow, hι0, hι1] at hx
    have h := hval (x.toAdd 0) (x.toAdd 1)
    rw [hx, map_one] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    rw [Prod.snd_one, one_def, DihedralGroup.r.injEq] at h2
    have h1' : (0 : ℤ) = 2 * x.toAdd 1 := congrArg toAdd h1
    rw [torusEnd_eq x, show x.toAdd 1 = 0 by omega,
      show x.toAdd 0 = 0 from zero_dvd_iff.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 0).1 h2.symm),
          zpow_zero, zpow_zero,
      one_mul]
  have hflip : (MulAut.conj t).toMonoidHom.comp ι =
      ι.comp (torusMap (Matrix.diagonal ![-1, 1])) := by
    obtain ⟨h0, h1⟩ := torusMap_diagonal (-1) 1
    refine torusEnd_hom_ext ?_ ?_
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h0, map_zpow, zpow_neg_one]
      simpa [hι0] using hrel
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, zpow_one]
      simp [hι1, mul_assoc]
  refine ⟨ι, hι0, hι1, ⟨index_eq_two_of_closure (Sol.closure_gen _) hnot ⟨_, hι1⟩ ?_ ?_, ?_, hnot,
    hrel⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (DFunLike.congr_fun hflip x).symm⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hk : k < 2 := hk
    interval_cases k
    · exact Or.inl ⟨_, hι0⟩
    · exact Or.inr ⟨1, by rw [map_one]; exact (mul_inv_cancel t).symm⟩
  · simpa [hι0, hι1] using
      isLatticeBasis_range hinj

/-- **The cusp model is a mirrored cusp.** -/
theorem exists_isMirroredCusp_listed :
    ∃ ι : TorusEnd →* listedGroup cuspPresentation,
      ι firstVec = listedVal cuspPresentation [(0, true)] ∧
      ι secondVec = listedVal cuspPresentation [(1, true)] ∧ Function.Injective ι ∧
      IsMirroredCusp ι.range (listedVal cuspPresentation [(2, true)]) := by
  set x : listedGroup cuspPresentation := listedVal cuspPresentation [(0, true)] with hxdef
  set y : listedGroup cuspPresentation := listedVal cuspPresentation [(1, true)] with hydef
  set c : listedGroup cuspPresentation := listedVal cuspPresentation [(2, true)] with hcdef
  have hrel := fun w (hw : w ∈ cuspPresentation.2) =>
    Sol.eval_gen_relator (P := cuspPresentation) hw
  have hxy := hrel [(0, true), (1, true), (0, false), (1, false)] (by simp [cuspPresentation])
  have hc2 := hrel [(2, true), (2, true)] (by simp [cuspPresentation])
  have hcx := hrel [(2, true), (0, true), (2, false), (0, false)] (by simp [cuspPresentation])
  have hcy := hrel [(2, true), (1, true), (2, false), (1, false)] (by simp [cuspPresentation])
  simp only [Sol.eval_cons, Sol.eval_nil, cond_true, cond_false, mul_one] at hxy hc2 hcx hcy
  have key : ∀ g h : listedGroup cuspPresentation, g * (h * (g⁻¹ * h⁻¹)) = 1 → Commute g h :=
    fun g h e => mul_inv_eq_one.1 (by rw [← e]; group)
  have hxy : Commute x y := key x y hxy
  have hcx : Commute c x := key c x hcx
  have hcy : Commute c y := key c y hcy
  obtain ⟨ι, hι, -⟩ := existsUnique_torusMark hxy
  obtain ⟨hι0, hι1⟩ : ι firstVec = x ∧ ι secondVec = y := hι
  obtain ⟨π, hπ⟩ := Sol.exists_hom_of_eval (P := cuspPresentation)
    (fun k => if k = 0 then ((firstVec, 1) : TorusEnd × ℤˣ) else if k = 1 then (secondVec, 1)
      else if k = 2 then (1, -1) else 1)
    (fun k hk => by
      have hk : 3 ≤ k := hk
      rw [if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega),
        if_neg (show k ≠ 2 by omega)])
    (by simp [cuspPresentation, Prod.ext_iff])
  have hπx : π x = (firstVec, 1) := hπ 0
  have hπy : π y = (secondVec, 1) := hπ 1
  have hπc : π c = (1, -1) := hπ 2
  have hcomp : π.comp ι = MonoidHom.inl TorusEnd ℤˣ :=
    torusEnd_hom_ext (by simp [hι0, hπx])
      (by simp [hι1, hπy])
  have hinj : Function.Injective ι :=
    Function.Injective.of_comp (f := π) (by
      rw [← MonoidHom.coe_comp, hcomp]
      exact fun u v h => congrArg Prod.fst h)
  have hcen : ∀ z ∈ ι.range, Commute c z := by
    rintro _ ⟨v, rfl⟩
    rw [torusEnd_eq v, _root_.map_mul, map_zpow, map_zpow, hι0,
      hι1]
    exact (hcx.zpow_right _).mul_right (hcy.zpow_right _)
  have hnot : c ∉ ι.range := fun ⟨v, hv⟩ => by
    have := DFunLike.congr_fun hcomp v
    rw [MonoidHom.comp_apply, hv, hπc] at this
    have h' : (-1 : ℤˣ) = 1 := congrArg Prod.snd this
    exact absurd h' (by decide)
  refine ⟨ι, hι0, hι1, hinj, index_eq_two_of_closure (Sol.closure_gen _) hnot ⟨1, ?_⟩ ?_ ?_,
    hnot, hc2, hcen, ?_⟩
  · rw [map_one]
    exact hc2.symm
  · intro z hz
    rwa [(hcen z hz).eq, mul_inv_cancel_right]
  · rintro _ ⟨k, hk, rfl⟩
    have hk : k < 3 := hk
    interval_cases k
    · exact Or.inl ⟨_, hι0⟩
    · exact Or.inl ⟨_, hι1⟩
    · exact Or.inr ⟨1, by rw [map_one]; exact (mul_inv_cancel c).symm⟩
  · rintro _ ⟨v, rfl⟩ h
    rw [← _root_.map_mul, ← map_one ι] at h
    have h' := congrArg toAdd (hinj h)
    have hv : v = 1 := toAdd.injective (funext fun i => by
      have := congrFun h' i
      simp only [toAdd_mul, toAdd_one, Pi.add_apply, Pi.zero_apply] at this ⊢
      omega)
    rw [hv, map_one]

/-- **The Moebius model is a Moebius vertex.** -/
theorem exists_isMoebiusVertex_listed :
    ∃ ι : AnnulusEnd →* listedGroup moebiusPresentation,
      ι annulusGen =
        listedVal moebiusPresentation [(0, true)] * listedVal moebiusPresentation [(0, true)] ∧
      ι (1, sr 0) = listedVal moebiusPresentation [(1, true)] ∧
      ι (1, sr 1) = listedVal moebiusPresentation [(0, true), (1, true), (0, false)] ∧
      IsMoebiusVertex ι (listedVal moebiusPresentation [(0, true)]) := by
  set u : listedGroup moebiusPresentation := listedVal moebiusPresentation [(0, true)] with hudef
  set c : listedGroup moebiusPresentation := listedVal moebiusPresentation [(1, true)] with hcdef
  have hrel := fun w (hw : w ∈ moebiusPresentation.2) =>
    Sol.eval_gen_relator (P := moebiusPresentation) hw
  have hc2 := hrel [(1, true), (1, true)] (by simp [moebiusPresentation])
  have hcu := hrel [(1, true), (0, true), (0, true), (1, false), (0, false), (0, false)]
    (by simp [moebiusPresentation])
  simp only [Sol.eval_cons, Sol.eval_nil, cond_true, cond_false, mul_one] at hc2 hcu
  have hc2 : c * c = 1 := hc2
  have hcu : Commute (u * u) c := by
    refine (mul_inv_eq_one.1 ?_ : c * (u * u) = u * u * c).symm
    rw [← hcu]
    simp only [Sol.gen, ← hudef, ← hcdef]
    group
  have hconj : u * (u * c * u⁻¹) * u⁻¹ = c := by
    calc u * (u * c * u⁻¹) * u⁻¹ = u * u * c * (u * u)⁻¹ := by group
      _ = c := by rw [hcu.eq, mul_inv_cancel_right]
  have hcu' : Commute (u * u) (u * c * u⁻¹) := by
    calc u * u * (u * c * u⁻¹) = u * (u * u * c) * u⁻¹ := by group
      _ = u * (c * (u * u)) * u⁻¹ := by rw [hcu.eq]
      _ = u * c * u⁻¹ * (u * u) := by group
  have hsq : u * c * u⁻¹ * (u * c * u⁻¹) = 1 := by
    calc u * c * u⁻¹ * (u * c * u⁻¹) = u * (c * c) * u⁻¹ := by group
      _ = 1 := by rw [hc2]; group
  obtain ⟨ι, ⟨hι0, hι1, hι2⟩, -⟩ := existsUnique_annulusMark hcu hcu' hc2 hsq
  obtain ⟨π, hπ⟩ := Sol.exists_hom_of_eval (P := moebiusPresentation)
    (fun k => if k = 0 then ((ofAdd 1, sr 0) : AnnulusEnd) else if k = 1 then (1, sr 1) else 1)
    (fun k hk => by
      have hk : 2 ≤ k := hk
      rw [if_neg (show k ≠ 0 by omega), if_neg (show k ≠ 1 by omega)])
    (by simp [moebiusPresentation, Prod.ext_iff])
  have hπu : π u = (ofAdd 1, sr 0) := hπ 0
  have hπc : π c = (1, sr 1) := hπ 1
  have hval : ∀ (n : Multiplicative ℤ) (i : ZMod 0),
      π (ι (n, r i)) = (n * n, r (-2 * i)) ∧ π (ι (n, sr i)) = (n * n, sr (1 - 2 * i)) := by
    intro n i
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨n, rfl⟩ := ofAdd.surjective n
    have hn : π (ι (ofAdd n, 1)) = (ofAdd n * ofAdd n, 1) := by
      rw [show ((ofAdd n, 1) : AnnulusEnd) = annulusGen ^ n by
        ext <;> simp [annulusGen, ← ofAdd_zsmul], map_zpow, hι0, map_zpow, _root_.map_mul, hπu]
      simp [← ofAdd_zsmul, ← ofAdd_add, mul_two]
    have hr : π (ι (1, r (Int.cast i))) = (1, r (-2 * Int.cast i)) := by
      rw [show ((1, r (Int.cast i)) : AnnulusEnd) = ((1, sr 0) * (1, sr 1)) ^ i by simp, map_zpow,
        _root_.map_mul, hι1, hι2, map_zpow]
      simp [hπu, hπc, Prod.ext_iff]
      ring
    refine ⟨?_, ?_⟩
    · rw [show ((ofAdd n, r (Int.cast i)) : AnnulusEnd) = (ofAdd n, 1) * (1, r (Int.cast i)) by
        simp, _root_.map_mul, _root_.map_mul, hn, hr]
      simp
    · rw [show ((ofAdd n, sr (Int.cast i)) : AnnulusEnd) =
          (ofAdd n, 1) * ((1, sr 0) * (1, r (Int.cast i))) by simp, _root_.map_mul, _root_.map_mul,
        _root_.map_mul, _root_.map_mul, hn, hr, hι1, hπc]
      simp [sub_eq_add_neg]
  have hfst : ∀ z, (π (ι z)).1 = z.1 * z.1 := by
    rintro ⟨n, i | i⟩
    · rw [(hval n i).1]
    · rw [(hval n i).2]
  have hnot : u ∉ ι.range := fun ⟨z, hz⟩ => by
    have h := congrArg toAdd (hfst z)
    rw [hz, hπu, toAdd_ofAdd, toAdd_mul] at h
    omega
  have hinj : Function.Injective ι := by
    refine (injective_iff_map_eq_one ι).2 fun z hz => ?_
    have h := congrArg toAdd (hfst z)
    rw [hz, map_one, toAdd_mul, Prod.fst_one, toAdd_one] at h
    obtain ⟨n, i | i⟩ := z
    · have h2 := (hval n i).1
      rw [hz, map_one, Prod.ext_iff, Prod.snd_one, one_def, DihedralGroup.r.injEq] at h2
      refine Prod.ext (toAdd.injective (by rw [Prod.fst_one, toAdd_one]; omega)) ?_
      rw [Prod.snd_one, one_def, DihedralGroup.r.injEq]
      have := h2.2
      simp only [ZMod] at *
      omega
    · have h2 := (hval n i).2
      rw [hz, map_one, Prod.ext_iff] at h2
      exact nomatch (h2.2 : (r 0 : DihedralGroup 0) = sr _)
  have hflip : (MulAut.conj u).toMonoidHom.comp ι = ι.comp (annulusMap 1 (-1)) := by
    have hsq' : (u * (u * c * u⁻¹) * u⁻¹) * (u * (u * c * u⁻¹) * u⁻¹) = 1 := by rw [hconj, hc2]
    refine (existsUnique_annulusMark hcu' (hconj.symm ▸ hcu) hsq hsq').unique
      ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
    · simp [hι0, mul_assoc]
    · simp [hι1]
    · simp [hι2]
    · rw [MonoidHom.comp_apply, show annulusMap 1 (-1) annulusGen = annulusGen by
        simp [annulusMap_apply, annulusGen], hι0]
    · rw [MonoidHom.comp_apply, show annulusMap 1 (-1) (1, sr 0) = (1, sr 1) by
        simp [annulusMap_apply, pairMap], hι2]
    · rw [MonoidHom.comp_apply, show annulusMap 1 (-1) (1, sr 1) = (1, sr 0) by
        simp [annulusMap_apply, pairMap], hι1, hconj]
  refine ⟨ι, hι0, hι1, hι2.trans ?_, ⟨hinj,
    index_eq_two_of_closure (Sol.closure_gen _) hnot ⟨_, hι0⟩ ?_ ?_, hnot, hι0.symm,
    DFunLike.congr_fun hflip⟩⟩
  · rw [Sol.listedVal_eq_eval, hudef, hcdef]
    simp [Sol.gen, mul_assoc]
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, (DFunLike.congr_fun hflip z).symm⟩
  · rintro _ ⟨k, hk, rfl⟩
    have hk : k < 2 := hk
    interval_cases k
    · exact Or.inr ⟨1, by rw [map_one]; exact (mul_inv_cancel u).symm⟩
    · exact Or.inl ⟨_, hι1⟩

end LowDimensionalTopology.Fibred
