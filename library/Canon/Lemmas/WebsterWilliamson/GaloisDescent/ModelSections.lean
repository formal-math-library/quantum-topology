import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Decomposition
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Invariants

/-!
# The fixed sections over a model

Let `M` be a model of a chart `P` over a field with `q ^ n` elements. The restriction to `P`
identifies the fixed sections of a Weil sheaf over `M` with the sections over `P` that the `n`-th
power of the Frobenius automorphism fixes.

## Main results

* `WebsterWilliamson.QuotientStack.Chart.Model.ext_of_pull`
* `WebsterWilliamson.QuotientStack.Chart.Model.exists_pull_eq`
* `WebsterWilliamson.QuotientStack.Chart.Model.bijective_map_extendHom`: all sections over the
  extension of scalars of the model.
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology

namespace WebsterWilliamson.QuotientStack.Chart.Model

open LisseEtale invariants Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {P : Chart S F} (M : P.Model)
  (V : WeilSheaf S F R) {m : ℕ}

attribute [local instance] hasSheafCompose_forget in
theorem existsUnique_map_eq {ψ : P ⟶ P} (h : ψ.power = Module.finrank k M.field)
    (h' : (Chart.toAffine S F).map ψ ≫ M.hom = M.hom) {c : V.obj.obj (op P)}
    (hc : V.obj.map ψ.op c = c) : ∃! y : V.obj.obj (op (M.scheme.extend F P.level)),
      ∀ i, V.obj.map (extendHom M.hom i le_rfl).op y = c :=
  M.existsUnique_section ((isSheaf_iff_isSheaf_of_type _ _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{0} R)) V.obj V.property))
      h h' (fun _ ↦ c) fun _ ↦ hc

variable {V} in
/-- A fixed section over a model is determined by its restriction to the chart. -/
theorem ext_of_pull (hm : P.level = m) {s t : invariants V.obj m M.scheme}
    (h : pull M.hom hm.le s = pull M.hom hm.le t) : s = t := by
  subst hm
  obtain ⟨ψ, hψ, hψ'⟩ := M.exists_frobenius 1
  rw [one_mul] at hψ
  have h₁ (s : invariants V.obj P.level M.scheme) (i : ℤ) :
      V.obj.map (extendHom M.hom i le_rfl).op s.1 = pull M.hom le_rfl s := by
    rw [← pull_eq (extendHom M.hom i le_rfl) le_rfl s, extendHom_comp_proj]
  have h₂ : V.obj.map ψ.op (pull M.hom le_rfl s) = pull M.hom le_rfl s := by
    rw [map_pull]
    congr 2
  exact Subtype.ext ((M.existsUnique_map_eq V hψ hψ' h₂).unique (h₁ s) fun i ↦
    (h₁ t i).trans h.symm)

variable {V} in
/-- A section over a chart that a suitable power of the Frobenius automorphism fixes comes from a
model. -/
theorem exists_pull_eq {ψ : P ⟶ P} (hψ : ψ.power = Module.finrank k M.field)
    (hψ' : (Chart.toAffine S F).map ψ ≫ M.hom = M.hom) {c : V.obj.obj (op P)}
    (hc : V.obj.map ψ.op c = c) :
    ∃ s : invariants V.obj P.level M.scheme, pull M.hom le_rfl s = c := by
  obtain ⟨y, hy, hy'⟩ := M.existsUnique_map_eq V hψ hψ' hc
  refine ⟨⟨y, fun j ↦ hy' _ fun i ↦ ?_⟩, hy 0⟩
  have e : extendHom M.hom i le_rfl ≫ extendFrobenius F P.level M.scheme j =
      extendHom M.hom (i + j) le_rfl :=
    extend_hom_ext (by rw [Chart.power_comp]; rfl) (by simp)
  exact (congr($(V.obj.map_comp (extendFrobenius F P.level M.scheme j).op
    (extendHom M.hom i le_rfl).op) y)).symm.trans
      ((congrArg (fun f ↦ V.obj.map f.op y) e).trans (hy _))

variable {M} in
theorem comp_extendHom {ψ : P ⟶ P} (h : (Chart.toAffine S F).map ψ ≫ M.hom = M.hom) (i : ℤ) :
    ψ ≫ extendHom M.hom i (le_refl P.level) = extendHom M.hom (ψ.power + i) (le_refl P.level) :=
  extend_hom_ext (by rw [Chart.power_comp]; rfl) (by simp [h])

attribute [local instance] hasSheafCompose_forget in
/-- A section over the extension of scalars of a model, whose field has degree `n` over `k`,
consists of `n` sections over the chart. -/
theorem bijective_map_extendHom : Function.Bijective
    fun (y : V.obj.obj (op (M.scheme.extend F P.level))) (i : Fin (Module.finrank k M.field)) ↦
      V.obj.map (extendHom M.hom i le_rfl).op y := by
  have hV := (isSheaf_iff_isSheaf_of_type _ _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{0} R)) V.obj V.property)
  let n := Module.finrank k M.field
  have hn : 0 < n := Module.finrank_pos
  choose ψ hψ hψ' using M.exists_frobenius
  have h₁ : (ψ 1).power = n := (hψ 1).trans (one_mul _)
  have hd (i : ℤ) : i % n < n := i.emod_lt_of_pos (by exact_mod_cast hn)
  have hd' (i : ℤ) : 0 ≤ i % n := i.emod_nonneg (by exact_mod_cast hn.ne')
  let r (i : ℤ) : Fin n := ⟨(i % n).toNat, by have := hd i; have := hd' i; omega⟩
  have hr (i : ℤ) : ψ (i / n) ≫ extendHom M.hom (r i) le_rfl = extendHom M.hom i le_rfl := by
    rw [comp_extendHom (hψ' _), hψ]
    congr 1
    have e : ((r i : ℕ) : ℤ) = i % n := Int.toNat_of_nonneg (hd' i)
    rw [e]
    exact i.ediv_mul_add_emod n
  have hr' (y : V.obj.obj (op (M.scheme.extend F P.level))) (i : ℤ) :
      V.obj.map (ψ (i / n)).op (V.obj.map (extendHom M.hom (r i) le_rfl).op y) =
        V.obj.map (extendHom M.hom i le_rfl).op y :=
    congr($(V.obj.map_comp (extendHom M.hom (r i) le_rfl).op (ψ (i / n)).op) y).symm.trans
      (congrArg (fun f ↦ V.obj.map f.op y) (hr i))
  refine ⟨fun y y' h ↦ ?_, fun x ↦ ?_⟩
  · have h₂ (i : ℤ) : V.obj.map (ψ 1).op (V.obj.map (extendHom M.hom i le_rfl).op y') =
        V.obj.map (extendHom M.hom (i + n) le_rfl).op y' :=
      congr($(V.obj.map_comp (extendHom M.hom i le_rfl).op (ψ 1).op) y').symm.trans
        (congrArg (fun f ↦ V.obj.map f.op y') ((comp_extendHom (hψ' 1) i).trans (by
          rw [h₁, add_comm])))
    refine (M.existsUnique_section hV h₁ (hψ' 1) _ h₂).unique (fun i ↦ ?_) fun i ↦ rfl
    exact (hr' y i).symm.trans ((congrArg (V.obj.map (ψ (i / n)).op) (congrFun h (r i))).trans
      (hr' y' i))
  · let x' (i : ℤ) : V.obj.obj (op P) := V.obj.map (ψ (i / n)).op (x (r i))
    have hx (i : ℤ) : V.obj.map (ψ 1).op (x' i) = x' (i + n) := by
      have e₁ : r (i + n) = r i := Fin.ext (congrArg Int.toNat (i.add_emod_right n))
      have e₂ : ψ ((i + n) / n) = ψ 1 ≫ ψ (i / n) := by
        refine hom_ext_of_power (M := M) ?_ ?_
        · rw [Chart.power_comp, hψ, hψ, hψ, Int.add_ediv_of_dvd_right (dvd_refl _),
            Int.ediv_self (by exact_mod_cast hn.ne')]
          ring
        · rw [Functor.map_comp, Category.assoc, hψ', hψ', hψ']
      exact (congr($(V.obj.map_comp (ψ (i / n)).op (ψ 1).op) (x (r i)))).symm.trans
        (congrArg₂ (fun f j ↦ V.obj.map f.op (x j)) e₂.symm e₁.symm)
    obtain ⟨y, hy, -⟩ := M.existsUnique_section hV h₁ (hψ' 1) x' hx
    refine ⟨y, funext fun i ↦ (hy i).trans ?_⟩
    have e₁ : r i = i := Fin.ext (by
      change ((i : ℤ) % n).toNat = i
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2), Int.toNat_natCast])
    have e₂ : ψ (i / n) = 𝟙 P := by
      refine hom_ext_of_power (M := M) ?_ ((hψ' _).trans ?_)
      · rw [hψ, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast i.2), zero_mul]
        rfl
      · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact (congrArg₂ (fun f j ↦ V.obj.map f.op (x j)) e₂ e₁).trans congr($(V.obj.map_id _) (x i))

end WebsterWilliamson.QuotientStack.Chart.Model
