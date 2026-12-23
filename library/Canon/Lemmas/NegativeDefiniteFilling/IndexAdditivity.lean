/-
The index of an endomorphism in short exact sequences and for locally nilpotent endomorphisms.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.Module.SnakeLemma

/-!
# The index of the variable on modules with finitely many towers

An endomorphism with finite-dimensional kernel and cokernel has an index, additive in short exact
sequences.  A locally nilpotent one of index zero lives on a finite-dimensional space.  For the
action of `U` on `HF⁺` the index is the number of towers, and a group with no tower is finite.

## Main results

* `FloerAnalysis.IndexAdditivity.index_eq_add`: the index is additive.
* `FloerAnalysis.IndexAdditivity.exists_divisible`: the divisible part of finite codimension.
* `FloerAnalysis.IndexAdditivity.finiteDimensional_of_index_eq_zero`: no tower, so finite.
-/

open Function Module

noncomputable section

namespace FloerAnalysis.IndexAdditivity

variable {K : Type*} [Field K] {A B C : Type*} [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  {u : Module.End K A} {v : Module.End K B} {w : Module.End K C}

/-- The kernel and the cokernel of an endomorphism are finite dimensional. -/
def HasFiniteIndex (u : Module.End K A) : Prop :=
  FiniteDimensional K (LinearMap.ker u) ∧ FiniteDimensional K (A ⧸ LinearMap.range u)

/-- **The index is additive in short exact sequences.** -/
theorem index_eq_add (hu : HasFiniteIndex u) (hv : HasFiniteIndex v) (hw : HasFiniteIndex w)
    {i : A →ₗ[K] B} {p : B →ₗ[K] C} (hi : Injective i) (hp : Surjective p) (hex : Exact i p)
    (h₁ : i ∘ₗ u = v ∘ₗ i) (h₂ : p ∘ₗ v = w ∘ₗ p) :
    v.index = u.index + w.index := by
  have := hu.1; have := hu.2; have := hv.1; have := hv.2; have := hw.1; have := hw.2
  have hk₀ : ∀ a ∈ LinearMap.ker u, i a ∈ LinearMap.ker v := fun a ha => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← h₁, LinearMap.comp_apply,
      LinearMap.mem_ker.1 ha, map_zero]
  have hk₁ : ∀ b ∈ LinearMap.ker v, p b ∈ LinearMap.ker w := fun b hb => by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← h₂, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hb, map_zero]
  have hc₀ : LinearMap.range u ≤ (LinearMap.range v).comap i := by
    rintro _ ⟨a, rfl⟩
    exact ⟨i a, (LinearMap.congr_fun h₁ a).symm⟩
  have hc₁ : LinearMap.range v ≤ (LinearMap.range w).comap p := by
    rintro _ ⟨b, rfl⟩
    exact ⟨p b, (LinearMap.congr_fun h₂ b).symm⟩
  let f₀ : LinearMap.ker u →ₗ[K] LinearMap.ker v := i.restrict hk₀
  let f₁ : LinearMap.ker v →ₗ[K] LinearMap.ker w := p.restrict hk₁
  let π₀ := (LinearMap.range u).mkQ
  let π₁ := (LinearMap.range v).mkQ
  have hπ₀ : Exact u π₀ := LinearMap.exact_map_mkQ_range u
  have hπ₁ : Exact v π₁ := LinearMap.exact_map_mkQ_range v
  let δ := SnakeLemma.δ' u v w i p hex i p hex h₁ h₂ (LinearMap.ker w).subtype
    (LinearMap.exact_subtype_ker_map w) π₀ hπ₀ hp hi
  let f₃ : (A ⧸ LinearMap.range u) →ₗ[K] B ⧸ LinearMap.range v := Submodule.mapQ _ _ i hc₀
  let f₄ : (B ⧸ LinearMap.range v) →ₗ[K] C ⧸ LinearMap.range w := Submodule.mapQ _ _ p hc₁
  have h0 : Injective f₀ := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  have e1 : Exact f₀ f₁ := by
    rintro ⟨b, hb⟩
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := (hex b).1 (congrArg Subtype.val h)
      refine ⟨⟨a, hi ?_⟩, rfl⟩
      rw [← LinearMap.comp_apply, h₁, LinearMap.comp_apply, LinearMap.mem_ker.1 hb, map_zero]
    · rintro ⟨a, h⟩
      refine Subtype.ext ?_
      rw [← h]
      exact hex.apply_apply_eq_zero (a : A)
  have e2 : Exact f₁ δ :=
    SnakeLemma.exact_δ'_right u v w i p hex i p hex h₁ h₂ (LinearMap.ker v).subtype
      (LinearMap.exact_subtype_ker_map v) (LinearMap.ker w).subtype
      (LinearMap.exact_subtype_ker_map w) π₀ hπ₀ hp hi f₁ rfl Subtype.val_injective
  have e3 : Exact δ f₃ :=
    SnakeLemma.exact_δ'_left u v w i p hex i p hex h₁ h₂ (LinearMap.ker w).subtype
      (LinearMap.exact_subtype_ker_map w) π₀ hπ₀ π₁ hπ₁ hp hi f₃ (Submodule.mapQ_mkQ _ _ _)
      (Submodule.mkQ_surjective _)
  have e4 : Exact f₃ f₄ := by
    intro b'
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b'
    constructor
    · intro h
      obtain ⟨c, hc⟩ : p b ∈ LinearMap.range w := (Submodule.Quotient.mk_eq_zero _).1 h
      obtain ⟨b₁, rfl⟩ := hp c
      obtain ⟨a, ha⟩ := (hex (b - v b₁)).1 (by
        rw [map_sub, ← LinearMap.comp_apply p v, h₂, LinearMap.comp_apply, hc, sub_self])
      exact ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2
        ⟨-b₁, by rw [ha, map_neg]; abel⟩⟩
    · rintro ⟨a', h⟩
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a'
      rw [← h]
      change Submodule.Quotient.mk (p (i a)) = 0
      rw [hex.apply_apply_eq_zero, Submodule.Quotient.mk_zero]
  have h5 : Surjective f₄ := fun c' => by
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ c'
    obtain ⟨b, rfl⟩ := hp c
    exact ⟨Submodule.Quotient.mk b, rfl⟩
  have := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six f₀ f₁ δ f₃ f₄ h0 e1 e2 e3 e4 h5
  simp only [LinearMap.index_eq_finrank_sub]
  linarith

/-- On a finite-dimensional space every endomorphism has index zero. -/
theorem index_eq_zero [FiniteDimensional K A] (u : Module.End K A) : u.index = 0 := by
  rw [LinearMap.index_eq_of_finiteDimensional, sub_self]

/-- **A locally nilpotent endomorphism with finite kernel and cokernel has a divisible part of
finite codimension.** -/
theorem exists_divisible (hu : HasFiniteIndex u) (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0) :
    ∃ D : Submodule K A, FiniteDimensional K (A ⧸ D) ∧ (∀ a ∈ D, u a ∈ D) ∧
      ∀ a ∈ D, ∃ b ∈ D, u b = a := by
  classical
  have := hu.1; have := hu.2
  let D : ℕ → Submodule K A := fun n => LinearMap.range (u ^ n)
  have hD : ∀ n, D (n + 1) = (D n).map u := fun n => by
    simp only [D, pow_succ', Module.End.mul_eq_comp, LinearMap.range_comp]
  have hanti : ∀ n, D (n + 1) ≤ D n := fun n => by
    rintro _ ⟨a, rfl⟩
    exact ⟨u a, by rw [pow_succ, Module.End.mul_apply]⟩
  let W : ℕ → Submodule K A := fun n => LinearMap.ker u ⊓ D n
  have hWfd : ∀ n, FiniteDimensional K (W n) :=
    fun n => Submodule.finiteDimensional_of_le (inf_le_left : W n ≤ LinearMap.ker u)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, finrank K (W N) ≤ finrank K (W n) :=
    ⟨Function.argmin fun n => finrank K (W n), fun n =>
      Function.argmin_le (fun n => finrank K (W n)) n⟩
  have hDle : ∀ n, N ≤ n → D n ≤ D N := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih => exact (hanti n).trans ih
  have hW : ∀ n, N ≤ n → W (n + 1) = W n := fun n hn => by
    have := hWfd N
    have := hWfd n
    have h1 : W (n + 1) ≤ W n := inf_le_inf_left _ (hanti n)
    have h2 : W n ≤ W N := inf_le_inf_left _ (hDle n hn)
    refine Submodule.eq_of_le_of_finrank_le h1 ?_
    exact (Submodule.finrank_mono h2).trans (hN _)
  have hkey : ∀ j : ℕ, ∀ n, N ≤ n → ∀ a ∈ D n, (u ^ j) a = 0 → a ∈ D (n + 1) := by
    intro j
    induction j with
    | zero =>
      intro n _ a _ h
      rw [show a = 0 from h]
      exact zero_mem _
    | succ j ih =>
      intro n hn a ha h
      have hua : u a ∈ D (n + 2) := ih (n + 1) (by omega) (u a)
        (hD n ▸ Submodule.mem_map_of_mem ha) (by rwa [pow_succ, Module.End.mul_apply] at h)
      rw [hD (n + 1)] at hua
      obtain ⟨z, hz, hzu⟩ := hua
      have hmem : a - z ∈ W n :=
        ⟨LinearMap.mem_ker.2 (by rw [map_sub, hzu, sub_self]), sub_mem ha (hanti n hz)⟩
      rw [← hW n hn] at hmem
      simpa using add_mem hmem.2 hz
  have hfix : D (N + 1) = D N := le_antisymm (hanti N) fun a ha => by
    obtain ⟨j, hj⟩ := hnil a
    exact hkey j N le_rfl a ha hj
  obtain ⟨W₀, hW₀fg, hW₀⟩ : ∃ W₀ : Submodule K A, W₀.FG ∧ W₀ ⊔ LinearMap.range u = ⊤ := by
    obtain ⟨W₀, hc⟩ := Submodule.exists_isCompl (LinearMap.range u)
    have := (Submodule.quotientEquivOfIsCompl _ _ hc).finiteDimensional
    exact ⟨W₀, (Submodule.fg_iff_finiteDimensional _).2 this, hc.symm.sup_eq_top⟩
  obtain ⟨V, hVfg, hV⟩ : ∃ V : Submodule K A, V.FG ∧ V ⊔ D N = ⊤ := by
    suffices ∀ n, ∃ V : Submodule K A, V.FG ∧ V ⊔ D n = ⊤ from this N
    intro n
    induction n with
    | zero => exact ⟨⊥, Submodule.fg_bot, by simp [D, Module.End.one_eq_id]⟩
    | succ n ih =>
      obtain ⟨V, hVfg, hV⟩ := ih
      refine ⟨V ⊔ W₀.map (u ^ n), hVfg.sup (hW₀fg.map _), ?_⟩
      have hn : D n = W₀.map (u ^ n) ⊔ D (n + 1) := by
        rw [show D n = (⊤ : Submodule K A).map (u ^ n) from (Submodule.map_top _).symm, ← hW₀,
          Submodule.map_sup, ← LinearMap.range_comp]
        simp only [D, pow_succ, Module.End.mul_eq_comp]
      rw [sup_assoc, ← hn, hV]
  have := (Submodule.fg_iff_finiteDimensional V).1 hVfg
  have hQ : FiniteDimensional K (A ⧸ D N) := by
    refine Module.Finite.of_surjective ((D N).mkQ ∘ₗ V.subtype) fun q => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (hV ▸ Submodule.mem_top : a ∈ V ⊔ D N)
    exact ⟨⟨x, hx⟩, (Submodule.Quotient.eq _).2 (by simpa using neg_mem hy)⟩
  have hinv : ∀ a ∈ D N, u a ∈ D N := fun a ha =>
    hanti N (hD N ▸ Submodule.mem_map_of_mem ha)
  refine ⟨D N, hQ, hinv, fun a ha => ?_⟩
  rw [← hfix, hD] at ha
  exact ha

/-- **A locally nilpotent endomorphism of index zero lives on a finite-dimensional space.** -/
theorem finiteDimensional_of_index_eq_zero (hu : HasFiniteIndex u)
    (hnil : ∀ a, ∃ n : ℕ, (u ^ n) a = 0) (h0 : u.index = 0) : FiniteDimensional K A := by
  have := hu.1
  have := hu.2
  obtain ⟨D, hQ, hinv, hdiv⟩ := exists_divisible hu hnil
  let uD : Module.End K D := u.restrict hinv
  let uQ : Module.End K (A ⧸ D) := Submodule.mapQ _ _ u fun a ha => hinv a ha
  have hsurj : Surjective uD := fun ⟨a, ha⟩ => by
    obtain ⟨z, hz, rfl⟩ := hdiv a ha
    exact ⟨⟨z, hz⟩, rfl⟩
  have hfinD : HasFiniteIndex uD := by
    refine ⟨?_, ?_⟩
    · let j : LinearMap.ker uD →ₗ[K] LinearMap.ker u :=
        D.subtype.restrict fun x hx => congrArg Subtype.val (LinearMap.mem_ker.1 hx)
      exact FiniteDimensional.of_injective j fun x y h =>
        Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · rw [LinearMap.range_eq_top.2 hsurj]
      infer_instance
  have hadd := index_eq_add hfinD hu ⟨inferInstance, inferInstance⟩ (i := D.subtype)
    (p := D.mkQ) (u := uD) (v := u) (w := uQ) Subtype.val_injective
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _) rfl
    (Submodule.mapQ_mkQ D D u).symm
  have := hfinD.1
  rw [h0, index_eq_zero uQ, add_zero, LinearMap.index_of_surjective hsurj, eq_comm,
    Int.natCast_eq_zero, Submodule.finrank_eq_zero] at hadd
  have hbot : D = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
    obtain ⟨j, hj⟩ := hnil a
    induction j generalizing a with
    | zero => exact hj
    | succ j ih =>
      have hua : u a = 0 := ih (u a) (hinv a ha) (by rwa [pow_succ, Module.End.mul_apply] at hj)
      have : (⟨a, ha⟩ : D) ∈ LinearMap.ker uD := Subtype.ext hua
      rw [hadd] at this
      exact congrArg Subtype.val ((Submodule.mem_bot K).1 this)
  exact (Submodule.quotEquivOfEqBot _ hbot).finiteDimensional

end FloerAnalysis.IndexAdditivity

end
