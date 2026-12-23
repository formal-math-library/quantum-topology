import Canon.Lemmas.StatementNotions.CompleteHopf.Uniqueness
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Completions of filtered Hopf algebras

Every filtered algebra has a completion, and homomorphisms of filtered algebras extend to it.  So
every filtered Hopf algebra has a completion that is a complete Hopf algebra.

## Main results

* `StatementNotions.exists_isCompletion`
* `StatementNotions.IsCompletion.exists_algHom`
* `StatementNotions.exists_completeHopfAlgebra_completion`
-/

universe u

open scoped TensorProduct

namespace StatementNotions

variable {k : Type*} {B : Type u} [CommRing k] [Ring B] [Algebra k B] {E : ℕ → Submodule k B}

/-- **Every filtered algebra has a completion**, which is a filtered algebra. -/
theorem exists_isCompletion (hE : E 0 = ⊤) (hE' : Antitone E)
    (hmul : ∀ {i j x y}, x ∈ E i → y ∈ E j → x * y ∈ E (i + j)) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra k A) (F : ℕ → Submodule k A) (f : B →ₐ[k] A),
      IsCompletion E F f.toLinearMap ∧ ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j) := by
  let I : ℕ → Ideal B := fun m =>
    { carrier := E m
      add_mem' := add_mem
      zero_mem' := zero_mem _
      smul_mem' := fun b x hx => by
        have h := hmul (i := 0) (hE ▸ Submodule.mem_top : b ∈ E 0) hx
        rwa [zero_add] at h }
  have hI : ∀ m, (I m).IsTwoSided := fun m => ⟨fun {a} b ha => by
    have h := hmul (j := 0) ha (hE ▸ Submodule.mem_top : b ∈ E 0)
    exact h⟩
  have hI' : Antitone I := fun m m' h x hx => hE' h hx
  let C : Subalgebra k (∀ m, B ⧸ I m) :=
    { carrier := {x | ∀ m m' (h : m ≤ m'), Ideal.Quotient.factorₐ k (hI' h) (x m') = x m}
      mul_mem' := fun {x y} hx hy m m' h => by
        rw [Pi.mul_apply, Pi.mul_apply, map_mul, hx m m' h, hy m m' h]
      add_mem' := fun {x y} hx hy m m' h => by
        rw [Pi.add_apply, Pi.add_apply, map_add, hx m m' h, hy m m' h]
      algebraMap_mem' := fun r m m' h => by
        rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes] }
  let p : ∀ m, C →ₐ[k] B ⧸ I m := fun m => (Pi.evalAlgHom k _ m).comp C.val
  let f : B →ₐ[k] C := (AlgHom.pi (R := k) fun m => Ideal.Quotient.mkₐ k (I m)).codRestrict C
    fun _ _ _ _ => rfl
  have hp : ∀ m z, ∃ a, Ideal.Quotient.mk (I m) a = p m z := fun m z =>
    Ideal.Quotient.mk_surjective _
  have hp' : ∀ m m' (_ : m ≤ m') z a, Ideal.Quotient.mk (I m') a = p m' z →
      Ideal.Quotient.mk (I m) a = p m z := fun m m' h z a ha =>
    (congrArg (Ideal.Quotient.factorₐ k (hI' h)) ha).trans (z.2 m m' h)
  have hf : ∀ m a, p m (f a) = Ideal.Quotient.mk (I m) a := fun _ _ => rfl
  have hz : ∀ m a, Ideal.Quotient.mk (I m) a = 0 ↔ a ∈ E m := fun m a =>
    Ideal.Quotient.eq_zero_iff_mem
  refine ⟨C, inferInstance, inferInstance, fun m => LinearMap.ker (p m).toLinearMap, f,
    isCompletion_of_forall hE' (fun m m' h z hz' => ?_) (fun m a => hz m a) (fun m z => ?_)
      (fun z hz' => Subtype.ext (funext hz')) (fun a ha => ?_), fun {i j x y} hx hy => ?_⟩
  · exact (z.2 m m' h).symm.trans ((congrArg _ hz').trans (map_zero _))
  · obtain ⟨a, ha⟩ := hp m z
    exact ⟨a, sub_eq_zero.2 ha.symm⟩
  · refine ⟨⟨fun m => Ideal.Quotient.mk (I m) (a m), fun m m' h => ?_⟩, fun m =>
      sub_self (Ideal.Quotient.mk (I m) (a m))⟩
    exact Ideal.Quotient.eq.2 (ha m m' h)
  · obtain ⟨a, ha⟩ := hp (i + j) x
    obtain ⟨b, hb⟩ := hp (i + j) y
    have ha' := (hz i a).1 ((hp' i (i + j) (Nat.le_add_right i j) x a ha).trans hx)
    have hb' := (hz j b).1 ((hp' j (i + j) (Nat.le_add_left j i) y b hb).trans hy)
    change p (i + j) (x * y) = 0
    rw [map_mul, ← ha, ← hb, ← map_mul]
    exact (hz _ _).2 (hmul ha' hb')

/-- Homomorphisms of filtered algebras extend to completions. -/
theorem IsCompletion.exists_algHom {A A' : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k A']
    {F : ℕ → Submodule k A} {G : ℕ → Submodule k A'} {f : B →ₐ[k] A}
    (h : IsCompletion E F f.toLinearMap) (hE : E 0 = ⊤) (hG : IsCompletion G G LinearMap.id)
    (hG₀ : G 0 = ⊤) (hmul : ∀ {i j x y}, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    (hmul' : ∀ {i j x y}, x ∈ G i → y ∈ G j → x * y ∈ G (i + j)) (g : B →ₐ[k] A')
    (hg : ∀ m, E m ≤ (G m).comap g.toLinearMap) :
    ∃ φ : A →ₐ[k] A', (∀ b, φ (f b) = g b) ∧ ∀ m, F m ≤ (G m).comap φ.toLinearMap := by
  obtain ⟨φ, hφ, hφ'⟩ := h.exists_extension hG g.toLinearMap hg
  refine ⟨AlgHom.ofLinearMap φ ?_ ?_, hφ, hφ'⟩
  · exact (congrArg φ (map_one f)).symm.trans ((hφ 1).trans (map_one g))
  · refine h.map_mul_of_dense hE (fun z hz => hG.eq_zero hz) hG₀ hmul hmul' hφ' fun a b => ?_
    have h1 := hφ (a * b)
    rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul f, map_mul g] at h1
    exact h1.trans (congrArg₂ (· * ·) (hφ a) (hφ b)).symm

/-- The filtration of the tensor square of a filtered algebra is multiplicative. -/
theorem mul_mem_tensorFiltration (hmul : ∀ {i j x y}, x ∈ E i → y ∈ E j → x * y ∈ E (i + j))
    {i j : ℕ} {s t : B ⊗[k] B} (hs : s ∈ tensorFiltration E E i) (ht : t ∈ tensorFiltration E E j) :
    s * t ∈ tensorFiltration E E (i + j) := by
  refine (tensorFiltration_le (S := (tensorFiltration E E (i + j)).comap
    (LinearMap.mulRight k t))).2 (fun a b hab x hx y hy => ?_) hs
  refine (tensorFiltration_le (S := (tensorFiltration E E (i + j)).comap
    (LinearMap.mulLeft k (x ⊗ₜ[k] y)))).2 (fun a' b' hab' x' hx' y' hy' => ?_) ht
  rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_tensorFiltration (by omega) (hmul hx hx') (hmul hy hy')

/-- **Every filtered Hopf algebra has a completion that is a complete Hopf algebra**, with the
completed comultiplication, counit and antipode. -/
theorem exists_completeHopfAlgebra_completion {H : Type u} [Ring H] [HopfAlgebra k H]
    {E : ℕ → Submodule k H} (hE : E 0 = ⊤) (hE' : Antitone E)
    (hmul : ∀ {i j x y}, x ∈ E i → y ∈ E j → x * y ∈ E (i + j))
    (hΔ : ∀ {m x}, x ∈ E m → Coalgebra.comul (R := k) x ∈ tensorFiltration E E m)
    (hε : ∀ {x}, x ∈ E 1 → Coalgebra.counit (R := k) x = 0)
    (hS : ∀ {m x}, x ∈ E m → HopfAlgebra.antipode k x ∈ E m) :
    ∃ (A A₂ : Type u) (_ : Ring A) (_ : Algebra k A) (_ : Ring A₂) (_ : Algebra k A₂)
      (F : ℕ → Submodule k A) (F₂ : ℕ → Submodule k A₂) (l r Δ : A →ₐ[k] A₂)
      (T : CompleteHopfAlgebra F F₂ l r Δ) (f : H →ₐ[k] A), IsCompletion E F f.toLinearMap ∧
        ∀ x, Δ (f x) = tensorLift l r (TensorProduct.map f.toLinearMap f.toLinearMap
            (Coalgebra.comul x)) ∧ T.counit (f x) = Coalgebra.counit x ∧
          T.antipode (f x) = f (HopfAlgebra.antipode k x) := by
  obtain ⟨A, _, _, F, f, h, hF⟩ := exists_isCompletion hE hE' hmul
  obtain ⟨A₂, _, _, F₂, f₂, h₂, hF₂⟩ := exists_isCompletion (k := k) (tensorFiltration_zero hE hE)
    (antitone_tensorFiltration hE' hE') (mul_mem_tensorFiltration hmul)
  have hT := antitone_tensorFiltration hE' hE'
  have key : ∀ g : H →ₐ[k] H ⊗[k] H, (∀ {m x}, x ∈ E m → g x ∈ tensorFiltration E E m) →
      ∃ φ : A →ₐ[k] A₂, (∀ b, φ (f b) = f₂ (g b)) ∧ ∀ m, F m ≤ (F₂ m).comap φ.toLinearMap :=
    fun g hg => h.exists_algHom hE (h₂.isCompletion_id hT)
      (h₂.zero_eq_top (tensorFiltration_zero hE hE)) hF hF₂ (f₂.comp g)
      fun m x hx => h₂.mem_iff.2 (hg hx)
  obtain ⟨l, hl, hl'⟩ := key Algebra.TensorProduct.includeLeft fun hx =>
    tmul_mem_tensorFiltration (add_zero _) hx (hE ▸ Submodule.mem_top)
  obtain ⟨r, hr, hr'⟩ := key Algebra.TensorProduct.includeRight fun hx =>
    tmul_mem_tensorFiltration (zero_add _) (hE ▸ Submodule.mem_top) hx
  obtain ⟨Δ, hΔ₁, hΔ'⟩ := key (Bialgebra.comulAlgHom k H) hΔ
  obtain ⟨T, hT₁, hT₂⟩ := exists_completeHopfAlgebra hE hE' (fun b hb => hε hb)
    (fun m x hx => hS hx) h h₂ hF hF₂ hl hr hΔ₁ hl' hr' hΔ'
  exact ⟨A, A₂, _, _, _, _, F, F₂, l, r, Δ, T, f, h, fun x =>
    ⟨(hΔ₁ x).trans (tensorLift_map hl hr _).symm, hT₁ x, hT₂ x⟩⟩

end StatementNotions
