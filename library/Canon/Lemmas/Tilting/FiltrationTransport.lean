/-
Transport of a filtration along a semilinear additive equivalence.
-/
import Canon.Lemmas.Tilting.Filtration

/-!
# Transport of a filtration along a semilinear additive equivalence

Let `V` and `V'` be modules over a ring `A`, and let `c : V ≃+ V'` be an additive equivalence that
is semilinear in the following sense: there is a relation `τ` on `A`, every element `u'` of `A`
having a partner `u` with `τ u u'`, such that `c (u • x) = u' • c x` whenever `τ u u'`.  For the
bar map of a module of the quantum group `τ` relates `E_i` to `E_i`, `F_i` to `F_i`, `K_μ` to
`K_{-μ}` and a scalar to its image under the bar involution.

* `Tilting.HasFiltration.of_addEquiv`: a filtration of `V` with subquotients in a family `W`,
  every member of which has an additive self-equivalence that is semilinear in the same sense,
  gives a filtration of `V'` with subquotients in `W`.
-/

namespace Tilting

variable {A : Type*} [Ring A] {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module A (W i)] {V V' : Type*} [AddCommGroup V] [Module A V] [AddCommGroup V']
  [Module A V']

/-- **Transport of a filtration.**  Let `τ` be a relation on the ring `A` such that every `u'`
has a partner `u` with `τ u u'`, let `c : V ≃+ V'` satisfy `c (u • x) = u' • c x` whenever
`τ u u'`, and let every `W i` have an additive self-equivalence `b i` with
`b i (u • w) = u' • b i w` whenever `τ u u'`.  If `V` has a filtration with subquotients in the
family `W`, then so has `V'`: the images under `c` of the members of the filtration are
submodules, and `b i` composed with the map induced by the inverse of `c` identifies the
subquotients linearly. -/
theorem HasFiltration.of_addEquiv (τ : A → A → Prop) (hτ : ∀ u', ∃ u, τ u u') (c : V ≃+ V')
    (hc : ∀ u u', τ u u' → ∀ x, c (u • x) = u' • c x) (b : ∀ i, W i ≃+ W i)
    (hb : ∀ i u u', τ u u' → ∀ w, b i (u • w) = u' • b i w) (h : HasFiltration A W V) :
    HasFiltration A W V' := by
  have hsymm : ∀ u u', τ u u' → ∀ y, c.symm (u' • y) = u • c.symm y := by
    intro u u' huu y
    rw [AddEquiv.symm_apply_eq, hc u u' huu, AddEquiv.apply_symm_apply]
  -- the image of a submodule under `c` is a submodule
  obtain ⟨S, hS⟩ : ∃ S : Submodule A V → Submodule A V', ∀ N y, y ∈ S N ↔ c.symm y ∈ N :=
    ⟨fun N =>
      { carrier := {y | c.symm y ∈ N}
        add_mem' := fun {y y'} (hy : c.symm y ∈ N) (hy' : c.symm y' ∈ N) => by
          change c.symm (y + y') ∈ N
          rw [map_add]
          exact add_mem hy hy'
        zero_mem' := by
          change c.symm 0 ∈ N
          rw [map_zero]
          exact zero_mem N
        smul_mem' := fun u' y (hy : c.symm y ∈ N) => by
          obtain ⟨u, hu⟩ := hτ u'
          change c.symm (u' • y) ∈ N
          rw [hsymm u u' hu]
          exact N.smul_mem u hy },
      fun _ _ => Iff.rfl⟩
  obtain ⟨n, F, h0, hn, hmono, hstep⟩ := h
  refine ⟨n, fun j => S (F j), ?_, ?_, fun j y hy => ?_, fun j => ?_⟩
  · ext y
    rw [hS, h0, Submodule.mem_bot, Submodule.mem_bot, AddEquiv.map_eq_zero_iff]
  · ext y
    rw [hS, hn]
    exact ⟨fun _ => Submodule.mem_top, fun _ => Submodule.mem_top⟩
  · exact (hS _ _).mpr (hmono j ((hS _ _).mp hy))
  · obtain ⟨i, ⟨e⟩⟩ := hstep j
    obtain ⟨g, hg⟩ : ∃ g : S (F j.succ) →ₗ[A] W i, ∀ y : S (F j.succ),
        g y = b i (e (Submodule.Quotient.mk ⟨c.symm y.1, (hS _ _).mp y.2⟩)) :=
      ⟨{ toFun := fun y => b i (e (Submodule.Quotient.mk ⟨c.symm y.1, (hS _ _).mp y.2⟩))
         map_add' := fun y y' => by
           rw [← map_add, ← map_add, ← Submodule.Quotient.mk_add]
           exact congrArg (fun x => b i (e (Submodule.Quotient.mk x)))
             (Subtype.ext (map_add c.symm y.1 y'.1))
         map_smul' := fun u' y => by
           obtain ⟨u, hu⟩ := hτ u'
           rw [RingHom.id_apply, ← hb i u u' hu, ← map_smul e, ← Submodule.Quotient.mk_smul]
           exact congrArg (fun x => b i (e (Submodule.Quotient.mk x)))
             (Subtype.ext (hsymm u u' hu y.1)) },
        fun _ => rfl⟩
    have hsurj : Function.Surjective g := by
      intro w
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (e.symm ((b i).symm w))
      refine ⟨⟨c x.1, (hS _ _).mpr (by rw [AddEquiv.symm_apply_apply]; exact x.2)⟩, ?_⟩
      have hx' : (⟨c.symm (c x.1), by rw [AddEquiv.symm_apply_apply]; exact x.2⟩ : F j.succ) = x :=
        Subtype.ext (AddEquiv.symm_apply_apply c x.1)
      rw [hg]
      change b i (e (Submodule.Quotient.mk
        (⟨c.symm (c x.1), by rw [AddEquiv.symm_apply_apply]; exact x.2⟩ : F j.succ))) = w
      rw [hx', hx, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hker : LinearMap.ker g = (S (F j.castSucc)).submoduleOf (S (F j.succ)) := by
      ext y
      rw [LinearMap.mem_ker, hg, AddEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff,
        Submodule.Quotient.mk_eq_zero]
      exact (hS _ _).symm
    exact ⟨i, ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
      (g.quotKerEquivOfSurjective hsurj)⟩⟩

end Tilting
