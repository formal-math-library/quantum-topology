import Canon.Lemmas.Soergel.RouquierModel

/-!
# Recognising the Rouquier step on a complex of graded spaces

A complex of graded spaces with two families of operators of degree two, given degree by degree,
is a model of a complex of graded bimodules over the polynomial ring when it embeds in it, onto
the parts in shifted degrees, with all the operators.  If a second such complex arises from it by
the step of a crossing, in which a copy of the first, a copy multiplied by a variable, and a copy
in the neighbouring position make up the second, it is a model of the tensor product with the
Rouquier complex of the crossing.

## Main definitions

* `StatementNotions.WebsterWilliamson.OuterComplex`: the complexes of graded spaces.
* `StatementNotions.WebsterWilliamson.OuterComplex.Model`: models of complexes of bimodules.
* `StatementNotions.WebsterWilliamson.OuterComplex.UnitStep`,
  `StatementNotions.WebsterWilliamson.OuterComplex.MulStep`: the two kinds of steps.

## Main results

* `StatementNotions.WebsterWilliamson.OuterComplex.UnitStep.model`,
  `StatementNotions.WebsterWilliamson.OuterComplex.MulStep.model`: models of the tensor products.
-/

universe u v

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Soergel Soergel.BimoduleComplex

/-- A complex of graded `k`-modules with two families of `n` commuting operators of degree two,
given degree by degree: `X s c` is the part of degree `s` in position `c`, and the differential
`d` raises the position by one. -/
structure OuterComplex (k : Type) [CommRing k] (n : ℕ) where
  /-- The part of degree `s` in position `c`. -/
  X : ℤ → ℤ → Type u
  [addCommGroup : ∀ s c, AddCommGroup (X s c)]
  [module : ∀ s c, Module k (X s c)]
  /-- The operators of the first family. -/
  xl : Fin n → ∀ (c : ℤ) {s s' : ℤ}, s + 2 = s' → (X s c →ₗ[k] X s' c)
  /-- The operators of the second family. -/
  xr : Fin n → ∀ (c : ℤ) {s s' : ℤ}, s + 2 = s' → (X s c →ₗ[k] X s' c)
  /-- The differential. -/
  d : ∀ (s : ℤ) {c c' : ℤ}, c + 1 = c' → (X s c →ₗ[k] X s c')
  xl_xl : ∀ (p q : Fin n) (c : ℤ) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (m : X s c),
    xl p c h' (xl q c h m) = xl q c h' (xl p c h m)
  xr_xl : ∀ (p q : Fin n) (c : ℤ) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (m : X s c),
    xr p c h' (xl q c h m) = xl q c h' (xr p c h m)
  d_xl : ∀ (p : Fin n) {s s' c c' : ℤ} (h : s + 2 = s') (h' : c + 1 = c') (m : X s c),
    d s' h' (xl p c h m) = xl p c' h (d s h' m)

namespace OuterComplex

variable {k : Type} [CommRing k] {n : ℕ}

instance (M : OuterComplex.{u} k n) (s c : ℤ) : AddCommGroup (M.X s c) := M.addCommGroup s c

instance (M : OuterComplex.{u} k n) (s c : ℤ) : Module k (M.X s c) := M.module s c

/-- `M` is a model of the complex of bimodules `B`, with the degrees shifted by `p`: the part of
degree `s` in position `c` of `M` embeds onto the part of bidegree `(s + p, c)` of `B`, and the
operators of the two families are the left and the right multiplications by the variables. -/
structure Model (M : OuterComplex.{u} k n) (B : BimoduleComplex k n) (p : ℤ) where
  /-- The embedding. -/
  emb : ∀ s c : ℤ, M.X s c →ₗ[k] B.carrier
  injective : ∀ s c, Function.Injective (emb s c)
  range_eq : ∀ s c, LinearMap.range (emb s c) = B.piece (s + p) c
  xl : ∀ (q : Fin n) (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
    emb s' c (M.xl q c h m) = B.xl q (emb s c m)
  xr : ∀ (q : Fin n) (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
    emb s' c (M.xr q c h m) = B.xr q (emb s c m)
  d : ∀ (s : ℤ) {c c' : ℤ} (h : c + 1 = c') (m : M.X s c),
    emb s c' (M.d s h m) = B.d (emb s c m)

/-- The embedding of a model takes values in the part of the shifted degree. -/
theorem Model.mem {M : OuterComplex.{u} k n} {B : BimoduleComplex k n} {p : ℤ} (E : Model M B p)
    (s c : ℤ) (m : M.X s c) : E.emb s c m ∈ B.piece (s + p) c := by
  rw [← E.range_eq]
  exact LinearMap.mem_range_self _ m

/-- What the two kinds of steps for the variables `i` and `j` have in common: a map `v` from `M`
to `M'` of degree zero in the same position, over which `M'` satisfies the relations of a
projective line bundle: the operators with numbers other than `i` and `j` are unchanged, those
numbered `i` and `j` have the same sum and the same product as before. -/
structure Step (M : OuterComplex.{u} k n) (M' : OuterComplex.{v} k n) (i j : Fin n) where
  /-- The map from `M` to `M'`. -/
  v : ∀ s c : ℤ, M.X s c →ₗ[k] M'.X s c
  xl_v : ∀ (q : Fin n) (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c), q ≠ i → q ≠ j →
    M'.xl q c h (v s c m) = v s' c (M.xl q c h m)
  add_v : ∀ (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
    M'.xl i c h (v s c m) + M'.xl j c h (v s c m) = v s' c (M.xl i c h m + M.xl j c h m)
  mul_v : ∀ (c : ℤ) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (m : M.X s c),
    M'.xl i c h' (M'.xl j c h (v s c m)) = v s'' c (M.xl i c h' (M.xl j c h m))
  xr_v : ∀ (q : Fin n) (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
    M'.xr q c h (v s c m) = v s' c (M.xr q c h m)

/-- The step from `M` to `M'` for a crossing whose complex is `R → B`: the third copy of `M`,
embedded by `u`, has its degrees raised by two and lies one position lower, and its differential
is a unit times multiplication by the difference of the new variable `i` and the old variable
`j`. -/
structure UnitStep (M : OuterComplex.{u} k n) (M' : OuterComplex.{v} k n) (i j : Fin n) extends
    Step M M' i j where
  /-- The third copy. -/
  u : ∀ {s s' c c' : ℤ}, s + 2 = s' → c + 1 = c' → (M.X s c' →ₗ[k] M'.X s' c)
  /-- The unit. -/
  unit : kˣ
  xl_u : ∀ (q : Fin n) {s s' s'' c c' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (hc : c + 1 = c')
    (m : M.X s c'), M'.xl q c h' (u h hc m) = u h' hc (M.xl q c' h m)
  xr_u : ∀ (q : Fin n) {s s' s'' c c' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (hc : c + 1 = c')
    (m : M.X s c'), M'.xr q c h' (u h hc m) = u h' hc (M.xr q c' h m)
  d_v : ∀ (s : ℤ) {c c' : ℤ} (hc : c + 1 = c') (m : M.X s c),
    M'.d s hc (v s c m) = v s c' (M.d s hc m)
  d_u : ∀ {s s' c c' c'' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') (hc' : c' + 1 = c'')
    (m : M.X s c'), M'.d s' hc (u h hc m) = -u h hc' (M.d s hc' m) +
      (unit : k) • (M'.xl i c' h (v s c' m) - v s' c' (M.xl j c' h m))
  bijective : ∀ {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c'),
    Function.Bijective fun m : M.X s c' × M.X s' c × M.X s c =>
      u h hc m.1 + v s' c m.2.1 + M'.xl i c h (v s c m.2.2)

/-- The step from `M` to `M'` for a crossing whose complex is `B → R`: the third copy of `M`,
embedded by `u`, lies one position higher in the same degrees, and the differential maps the first
copy to it by a unit. -/
structure MulStep (M : OuterComplex.{u} k n) (M' : OuterComplex.{v} k n) (i j : Fin n) extends
    Step M M' i j where
  /-- The third copy. -/
  u : ∀ (s : ℤ) {c c' : ℤ}, c + 1 = c' → (M.X s c →ₗ[k] M'.X s c')
  /-- The unit. -/
  unit : kˣ
  xl_u : ∀ (q : Fin n) {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') (m : M.X s c),
    M'.xl q c' h (u s hc m) = u s' hc (M.xl q c h m)
  xr_u : ∀ (q : Fin n) {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') (m : M.X s c),
    M'.xr q c' h (u s hc m) = u s' hc (M.xr q c h m)
  d_v : ∀ (s : ℤ) {c c' : ℤ} (hc : c + 1 = c') (m : M.X s c),
    M'.d s hc (v s c m) = v s c' (M.d s hc m) + (unit : k) • u s hc m
  d_u : ∀ (s : ℤ) {c c' c'' : ℤ} (hc : c + 1 = c') (hc' : c' + 1 = c'') (m : M.X s c),
    M'.d s hc' (u s hc m) = -u s hc' (M.d s hc m)
  bijective : ∀ {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c'),
    Function.Bijective fun m : M.X s' c' × M.X s c' × M.X s' c =>
      v s' c' m.1 + M'.xl i c' h (v s c' m.2.1) + u s' hc m.2.2

section Bundle

variable {M : OuterComplex.{u} k n} {M' : OuterComplex.{v} k n} {i j : Fin n} (S : Step M M' i j)
  {B T : BimoduleComplex k n} {p : ℤ} (E : Model M B p)
  {ι : (Bfun i j B).carrier →ₗ[k] T.carrier} {α : ∀ s c : ℤ, M'.X s c →ₗ[k] T.carrier}

/-- The left multiplications on the first two copies are those of the model of `B ⊗ M`: on the
first copy. -/
theorem Step.map_xl_v (hij : i ≠ j) (hι : ∀ q b, ι ((Bfun i j B).xl q b) = T.xl q (ι b))
    (hv : ∀ s c m, α s c (S.v s c m) = ι (Bfun.inl (E.emb s c m)))
    (hx : ∀ (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
      α s' c (M'.xl i c h (S.v s c m)) = ι (Bfun.inr (E.emb s c m)))
    (q : Fin n) (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c) :
    α s' c (M'.xl q c h (S.v s c m)) = T.xl q (α s c (S.v s c m)) := by
  rw [hv, ← hι]
  by_cases hi : q = i
  · subst hi
    rw [hx]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_left hij, Bfun.fst_inl, Bfun.snd_inl, Bfun.fst_inr]
    · simp [Bfun.snd_xl, eps_left hij, Bfun.fst_inl, Bfun.snd_inl, Bfun.snd_inr]
  by_cases hj : q = j
  · subst hj
    have h₁ := S.add_v c h m
    rw [← eq_sub_iff_add_eq'] at h₁
    rw [h₁, map_sub, hv, hx, ← map_sub]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_right hij, Bfun.fst_inl, Bfun.snd_inl, Bfun.fst_inr, E.xl, add_comm]
    · simp [Bfun.snd_xl, eps_right hij, Bfun.fst_inl, Bfun.snd_inl, Bfun.snd_inr]
  · rw [S.xl_v q c h m hi hj, hv, E.xl]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_of_ne hi hj, Bfun.fst_inl]
    · simp [Bfun.snd_xl, eps_of_ne hi hj, Bfun.snd_inl]

/-- The left multiplications on the first two copies are those of the model of `B ⊗ M`: on the
second copy. -/
theorem Step.map_xl_xl_v (hij : i ≠ j) (hι : ∀ q b, ι ((Bfun i j B).xl q b) = T.xl q (ι b))
    (hv : ∀ s c m, α s c (S.v s c m) = ι (Bfun.inl (E.emb s c m)))
    (hx : ∀ (c : ℤ) {s s' : ℤ} (h : s + 2 = s') (m : M.X s c),
      α s' c (M'.xl i c h (S.v s c m)) = ι (Bfun.inr (E.emb s c m)))
    (q : Fin n) (c : ℤ) {s s' s'' : ℤ} (h : s + 2 = s') (h' : s' + 2 = s'') (m : M.X s c) :
    α s'' c (M'.xl q c h' (M'.xl i c h (S.v s c m))) =
      T.xl q (α s' c (M'.xl i c h (S.v s c m))) := by
  rw [hx, ← hι]
  by_cases hi : q = i
  · subst hi
    have h₁ := S.add_v c h m
    rw [← eq_sub_iff_add_eq] at h₁
    rw [h₁, map_sub, map_sub, S.mul_v, hv, hx, ← map_sub]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_left hij, E.xl]
    · simp [Bfun.snd_xl, eps_left hij, E.xl]
  by_cases hj : q = j
  · subst hj
    rw [M'.xl_xl, S.mul_v, hv]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_right hij, E.xl]
    · simp [Bfun.snd_xl, eps_right hij]
  · rw [M'.xl_xl, S.xl_v q c h m hi hj, hx, E.xl]
    congr 1
    refine Bfun.ext ?_ ?_
    · simp [Bfun.fst_xl, eps_of_ne hi hj]
    · simp [Bfun.snd_xl, eps_of_ne hi hj]

end Bundle

section Unit

variable {M : OuterComplex.{u} k n} {M' : OuterComplex.{v} k n} {i j : Fin n}

namespace UnitStep

variable (S : UnitStep M M' i j)

/-- The three copies of `M` in `M'`, as one linear equivalence. -/
def splitting {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') :
    (M.X s c' × M.X s' c × M.X s c) ≃ₗ[k] M'.X s' c :=
  LinearEquiv.ofBijective
    ((S.u h hc).coprod ((S.v s' c).coprod (M'.xl i c h ∘ₗ S.v s c))) (by
      convert S.bijective h hc using 2 with m
      simp [add_assoc])

theorem splitting_apply {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c')
    (m : M.X s c' × M.X s' c × M.X s c) : S.splitting h hc m =
      S.u h hc m.1 + (S.v s' c m.2.1 + M'.xl i c h (S.v s c m.2.2)) := by
  simp [splitting]

/-- Two linear maps that agree on the three copies are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module k W] {s s' c c' : ℤ} (h : s + 2 = s')
    (hc : c + 1 = c') {f g : M'.X s' c →ₗ[k] W} (hu : ∀ m, f (S.u h hc m) = g (S.u h hc m))
    (hv : ∀ m, f (S.v s' c m) = g (S.v s' c m))
    (hx : ∀ m, f (M'.xl i c h (S.v s c m)) = g (M'.xl i c h (S.v s c m))) : f = g := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨m, rfl⟩ := (S.splitting h hc).surjective m
  rw [splitting_apply, map_add, map_add, map_add, map_add, hu, hv, hx]

variable {B : BimoduleComplex k n} {p : ℤ} (E : Model M B p)

/-- The embedding of `M'` into the tensor product of the model of `M` with the complex `R → B`. -/
def emb (s c : ℤ) : M'.X s c →ₗ[k] (Fm i j B).carrier :=
  Fm.lift i j ((S.unit : k) • E.emb (s - 2) (c + 1) ∘ₗ LinearMap.fst k _ _)
    (E.emb s c ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _)
    (E.emb (s - 2) c ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _) ∘ₗ
      (S.splitting (sub_add_cancel s 2) rfl).symm.toLinearMap

theorem emb_splitting {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c')
    (m : M.X s c' × M.X s' c × M.X s c) : S.emb E s' c (S.splitting h hc m) =
      Fm.i0 i j ((S.unit : k) • E.emb s c' m.1) + (Fm.i1 i j (E.emb s' c m.2.1) +
        Fm.i2 i j (E.emb s c m.2.2)) := by
  obtain rfl : s = s' - 2 := by omega
  subst hc
  refine Fm.ext ?_ ?_ ?_
  · simp [emb, Fm.p0_lift, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2]
  · simp [emb, Fm.p1_lift, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2]
  · simp [emb, Fm.p2_lift, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2]

theorem emb_u {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') (m : M.X s c') :
    S.emb E s' c (S.u h hc m) = Fm.i0 i j ((S.unit : k) • E.emb s c' m) := by
  have := S.emb_splitting E h hc (m, 0, 0)
  simpa [splitting_apply] using this

theorem emb_v (s c : ℤ) (m : M.X s c) : S.emb E s c (S.v s c m) = Fm.i1 i j (E.emb s c m) := by
  have := S.emb_splitting E (sub_add_cancel s 2) rfl (0, m, 0)
  simpa [splitting_apply] using this

theorem emb_xl_v {s s' : ℤ} (c : ℤ) (h : s + 2 = s') (m : M.X s c) :
    S.emb E s' c (M'.xl i c h (S.v s c m)) = Fm.i2 i j (E.emb s c m) := by
  have := S.emb_splitting E h rfl (0, 0, m)
  simpa [splitting_apply] using this

/-- **The step of a crossing with complex `R → B`.**  If `M` is a model of `B`, then `M'` is a
model of the tensor product of the complex of the crossing with `B`. -/
def model (hij : i ≠ j) : Model M' (Fm i j B) (p - 1) where
  emb := S.emb E
  injective s c := by
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    obtain ⟨⟨m₀, m₁, m₂⟩, rfl⟩ := (S.splitting (sub_add_cancel s 2) rfl).surjective m
    rw [emb_splitting] at hm
    have h₀ := congrArg (Fm.p0 i j) hm
    have h₁ := congrArg (Fm.p1 i j) hm
    have h₂ := congrArg (Fm.p2 i j) hm
    simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0,
      Fm.p2_i1, Fm.p2_i2, add_zero, zero_add, map_zero] at h₀ h₁ h₂
    have h₀' : E.emb (s - 2) (c + 1) m₀ = 0 := by
      have := congrArg ((S.unit⁻¹ : kˣ) • ·) h₀
      simpa [smul_smul, Units.smul_def] using this
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₀'
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₁
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₂
    exact map_zero _
  range_eq s c := by
    refine le_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨m, rfl⟩
      obtain ⟨⟨m₀, m₁, m₂⟩, rfl⟩ := (S.splitting (sub_add_cancel s 2) rfl).surjective m
      rw [emb_splitting, Fm.mem_piece_iff]
      simp only [map_add, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, Fm.p2_i0,
        Fm.p2_i1, Fm.p2_i2, add_zero, zero_add]
      have h₀ := E.mem _ _ m₀
      have h₁ := E.mem _ _ m₁
      have h₂ := E.mem _ _ m₂
      refine ⟨Submodule.smul_mem _ _ ?_, ?_, ?_⟩
      · rwa [show s + (p - 1) - 1 = s - 2 + p by ring, show c - -1 = c + 1 by ring]
      · rwa [show s + (p - 1) + 1 = s + p by ring]
      · rwa [show s + (p - 1) - 1 = s - 2 + p by ring]
    · rw [Fm.mem_piece_iff, show s + (p - 1) - 1 = s - 2 + p by ring,
        show c - -1 = c + 1 by ring, show s + (p - 1) + 1 = s + p by ring, ← E.range_eq,
        ← E.range_eq, ← E.range_eq] at ht
      obtain ⟨⟨m₀, h₀⟩, ⟨m₁, h₁⟩, m₂, h₂⟩ := ht
      refine ⟨S.splitting (sub_add_cancel s 2) rfl ((S.unit⁻¹ : kˣ) • m₀, m₁, m₂), ?_⟩
      rw [emb_splitting]
      refine Fm.ext ?_ ?_ ?_
      · simp [Fm.p0_i0, Fm.p0_i1, Fm.p0_i2, ← h₀, Units.smul_def, smul_smul]
      · simp [Fm.p1_i0, Fm.p1_i1, Fm.p1_i2, ← h₁]
      · simp [Fm.p2_i0, Fm.p2_i1, Fm.p2_i2, ← h₂]
  xl q c s s' h m := by
    have hι : ∀ (q : Fin n) (b : (Bfun i j B).carrier), (twist.inr ((Bfun i j B).xl q b) :
        (Fm i j B).carrier) = (Fm i j B).xl q (twist.inr b) := fun q b =>
      twist.ext (map_zero ((shift 1 (-1) B).xl q)).symm rfl
    refine LinearMap.congr_fun (f := S.emb E s' c ∘ₗ M'.xl q c h) (g := (Fm i j B).xl q ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) rfl (fun m => ?_) (fun m => ?_)
        fun m => ?_) m
    · simp only [LinearMap.comp_apply]
      rw [S.xl_u q (sub_add_cancel s 2) h, emb_u, emb_u, E.xl]
      refine Fm.ext ?_ ?_ ?_
      · simp [Fm.p0_xl, Fm.p0_i0]
      · simp [Fm.p1_xl, Fm.p1_i0, Fm.p2_i0]
      · simp [Fm.p2_xl, Fm.p1_i0, Fm.p2_i0]
    · exact S.map_xl_v E (T := Fm i j B) (ι := twist.inr) (α := S.emb E) hij hι (S.emb_v E)
        (fun c _ _ h m => S.emb_xl_v E c h m) q c h m
    · exact S.map_xl_xl_v E (T := Fm i j B) (ι := twist.inr) (α := S.emb E) hij hι (S.emb_v E)
        (fun c _ _ h m => S.emb_xl_v E c h m) q c (sub_add_cancel s 2) h m
  xr q c s s' h m := by
    refine LinearMap.congr_fun (f := S.emb E s' c ∘ₗ M'.xr q c h) (g := (Fm i j B).xr q ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) rfl (fun m => ?_) (fun m => ?_)
        fun m => ?_) m
    · simp only [LinearMap.comp_apply]
      rw [S.xr_u q (sub_add_cancel s 2) h, emb_u, emb_u, E.xr]
      refine Fm.ext ?_ ?_ ?_ <;> simp [Fm.p0_xr, Fm.p1_xr, Fm.p2_xr, Fm.p0_i0, Fm.p1_i0, Fm.p2_i0]
    · simp only [LinearMap.comp_apply]
      rw [S.xr_v, emb_v, emb_v, E.xr]
      refine Fm.ext ?_ ?_ ?_ <;> simp [Fm.p0_xr, Fm.p1_xr, Fm.p2_xr, Fm.p0_i1, Fm.p1_i1, Fm.p2_i1]
    · simp only [LinearMap.comp_apply]
      rw [M'.xr_xl, S.xr_v, emb_xl_v, emb_xl_v, E.xr]
      refine Fm.ext ?_ ?_ ?_ <;> simp [Fm.p0_xr, Fm.p1_xr, Fm.p2_xr, Fm.p0_i2, Fm.p1_i2, Fm.p2_i2]
  d s c c' h m := by
    refine LinearMap.congr_fun (f := S.emb E s c' ∘ₗ M'.d s h) (g := (Fm i j B).d ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) h (fun m => ?_) (fun m => ?_)
        fun m => ?_) m
    · simp only [LinearMap.comp_apply]
      rw [S.d_u (sub_add_cancel s 2) h rfl, map_add, map_neg, map_smul, map_sub, emb_u, emb_u,
        emb_v, emb_xl_v, E.d, E.xl]
      refine Fm.ext ?_ ?_ ?_
      · simp [Fm.p0_d, Fm.p0_i0, Fm.p0_i1, Fm.p0_i2]
      · simp [Fm.p1_d, Fm.p0_i0, Fm.p1_i0, Fm.p1_i1, Fm.p1_i2]
      · simp [Fm.p2_d, Fm.p0_i0, Fm.p2_i0, Fm.p2_i1, Fm.p2_i2]
    · simp only [LinearMap.comp_apply]
      rw [S.d_v, emb_v, emb_v, E.d]
      refine Fm.ext ?_ ?_ ?_
      · simp [Fm.p0_d, Fm.p0_i1]
      · simp [Fm.p1_d, Fm.p0_i1, Fm.p1_i1]
      · simp [Fm.p2_d, Fm.p0_i1, Fm.p2_i1]
    · simp only [LinearMap.comp_apply]
      rw [M'.d_xl, S.d_v, emb_xl_v, emb_xl_v, E.d]
      refine Fm.ext ?_ ?_ ?_
      · simp [Fm.p0_d, Fm.p0_i2]
      · simp [Fm.p1_d, Fm.p0_i2, Fm.p1_i2]
      · simp [Fm.p2_d, Fm.p0_i2, Fm.p2_i2]

end UnitStep

end Unit

section Mul

variable {M : OuterComplex.{u} k n} {M' : OuterComplex.{v} k n} {i j : Fin n}

namespace MulStep

variable (S : MulStep M M' i j)

/-- The three copies of `M` in `M'`, as one linear equivalence. -/
def splitting {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c') :
    (M.X s' c' × M.X s c' × M.X s' c) ≃ₗ[k] M'.X s' c' :=
  LinearEquiv.ofBijective
    ((S.v s' c').coprod ((M'.xl i c' h ∘ₗ S.v s c').coprod (S.u s' hc))) (by
      convert S.bijective h hc using 2 with m
      simp [add_assoc])

theorem splitting_apply {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c')
    (m : M.X s' c' × M.X s c' × M.X s' c) : S.splitting h hc m =
      S.v s' c' m.1 + (M'.xl i c' h (S.v s c' m.2.1) + S.u s' hc m.2.2) := by
  simp [splitting]

/-- Two linear maps that agree on the three copies are equal. -/
theorem hom_ext {W : Type*} [AddCommGroup W] [Module k W] {s s' c c' : ℤ} (h : s + 2 = s')
    (hc : c + 1 = c') {f g : M'.X s' c' →ₗ[k] W} (hv : ∀ m, f (S.v s' c' m) = g (S.v s' c' m))
    (hx : ∀ m, f (M'.xl i c' h (S.v s c' m)) = g (M'.xl i c' h (S.v s c' m)))
    (hu : ∀ m, f (S.u s' hc m) = g (S.u s' hc m)) : f = g := by
  refine LinearMap.ext fun m => ?_
  obtain ⟨m, rfl⟩ := (S.splitting h hc).surjective m
  rw [splitting_apply, map_add, map_add, map_add, map_add, hu, hv, hx]

variable {B : BimoduleComplex k n} {p : ℤ} (E : Model M B p)

/-- The embedding of `M'` into the tensor product of the model of `M` with the complex `B → R`. -/
def emb (s c : ℤ) : M'.X s c →ₗ[k] (Fp i j B).carrier :=
  Fp.lift i j (E.emb s c ∘ₗ LinearMap.fst k _ _)
    (E.emb (s - 2) c ∘ₗ LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _)
    (((S.unit⁻¹ : kˣ) : k) • E.emb s (c - 1) ∘ₗ LinearMap.snd k _ _ ∘ₗ LinearMap.snd k _ _) ∘ₗ
      (S.splitting (sub_add_cancel s 2) (sub_add_cancel c 1)).symm.toLinearMap

theorem emb_splitting {s s' c c' : ℤ} (h : s + 2 = s') (hc : c + 1 = c')
    (m : M.X s' c' × M.X s c' × M.X s' c) : S.emb E s' c' (S.splitting h hc m) =
      Fp.i0 i j (E.emb s' c' m.1) + (Fp.i1 i j (E.emb s c' m.2.1) +
        Fp.i2 i j (((S.unit⁻¹ : kˣ) : k) • E.emb s' c m.2.2)) := by
  obtain rfl : s = s' - 2 := by omega
  obtain rfl : c = c' - 1 := by omega
  refine Fp.ext ?_ ?_ ?_
  · simp [emb, Fp.p0_lift, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2]
  · simp [emb, Fp.p1_lift, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2]
  · simp [emb, Fp.p2_lift, Fp.p2_i0, Fp.p2_i1, Fp.p2_i2]

theorem emb_u (s : ℤ) {c c' : ℤ} (hc : c + 1 = c') (m : M.X s c) :
    S.emb E s c' (S.u s hc m) = Fp.i2 i j (((S.unit⁻¹ : kˣ) : k) • E.emb s c m) := by
  have := S.emb_splitting E (sub_add_cancel s 2) hc (0, 0, m)
  simpa [splitting_apply] using this

theorem emb_v (s c : ℤ) (m : M.X s c) : S.emb E s c (S.v s c m) = Fp.i0 i j (E.emb s c m) := by
  have := S.emb_splitting E (sub_add_cancel s 2) (sub_add_cancel c 1) (m, 0, 0)
  simpa [splitting_apply] using this

theorem emb_xl_v {s s' : ℤ} (c : ℤ) (h : s + 2 = s') (m : M.X s c) :
    S.emb E s' c (M'.xl i c h (S.v s c m)) = Fp.i1 i j (E.emb s c m) := by
  have := S.emb_splitting E h (sub_add_cancel c 1) (0, m, 0)
  simpa [splitting_apply] using this

/-- **The step of a crossing with complex `B → R`.**  If `M` is a model of `B`, then `M'` is a
model of the tensor product of the complex of the crossing with `B`. -/
def model (hij : i ≠ j) : Model M' (Fp i j B) (p - 1) where
  emb := S.emb E
  injective s c := by
    refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    obtain ⟨⟨m₀, m₁, m₂⟩, rfl⟩ :=
      (S.splitting (sub_add_cancel s 2) (sub_add_cancel c 1)).surjective m
    rw [emb_splitting] at hm
    have h₀ := congrArg (Fp.p0 i j) hm
    have h₁ := congrArg (Fp.p1 i j) hm
    have h₂ := congrArg (Fp.p2 i j) hm
    simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, Fp.p2_i0,
      Fp.p2_i1, Fp.p2_i2, add_zero, zero_add, map_zero] at h₀ h₁ h₂
    have h₂' : E.emb s (c - 1) m₂ = 0 := by
      have := congrArg (S.unit • ·) h₂
      simpa [smul_smul, Units.smul_def] using this
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₀
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₁
    obtain rfl := (injective_iff_map_eq_zero _).1 (E.injective _ _) _ h₂'
    exact map_zero _
  range_eq s c := by
    refine le_antisymm ?_ fun t ht => ?_
    · rintro _ ⟨m, rfl⟩
      obtain ⟨⟨m₀, m₁, m₂⟩, rfl⟩ :=
        (S.splitting (sub_add_cancel s 2) (sub_add_cancel c 1)).surjective m
      rw [emb_splitting, Fp.mem_piece_iff]
      simp only [map_add, Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, Fp.p2_i0,
        Fp.p2_i1, Fp.p2_i2, add_zero, zero_add]
      have h₀ := E.mem _ _ m₀
      have h₁ := E.mem _ _ m₁
      have h₂ := E.mem _ _ m₂
      refine ⟨?_, ?_, Submodule.smul_mem _ _ ?_⟩
      · rwa [show s + (p - 1) + 1 = s + p by ring]
      · rwa [show s + (p - 1) - 1 = s - 2 + p by ring]
      · rwa [show s + (p - 1) - -1 = s + p by ring]
    · rw [Fp.mem_piece_iff, show s + (p - 1) - 1 = s - 2 + p by ring,
        show s + (p - 1) - -1 = s + p by ring, show s + (p - 1) + 1 = s + p by ring, ← E.range_eq,
        ← E.range_eq, ← E.range_eq] at ht
      obtain ⟨⟨m₀, h₀⟩, ⟨m₁, h₁⟩, m₂, h₂⟩ := ht
      refine ⟨S.splitting (sub_add_cancel s 2) (sub_add_cancel c 1) (m₀, m₁, S.unit • m₂), ?_⟩
      rw [emb_splitting]
      refine Fp.ext ?_ ?_ ?_
      · simp [Fp.p0_i0, Fp.p0_i1, Fp.p0_i2, ← h₀]
      · simp [Fp.p1_i0, Fp.p1_i1, Fp.p1_i2, ← h₁]
      · simp [Fp.p2_i0, Fp.p2_i1, Fp.p2_i2, ← h₂, Units.smul_def, smul_smul]
  xl q c s s' h m := by
    have hι : ∀ (q : Fin n) (b : (Bfun i j B).carrier), (twist.inl ((Bfun i j B).xl q b) :
        (Fp i j B).carrier) = (Fp i j B).xl q (twist.inl b) := fun q b =>
      twist.ext rfl (map_zero ((shift (-1) 1 B).xl q)).symm
    refine LinearMap.congr_fun (f := S.emb E s' c ∘ₗ M'.xl q c h) (g := (Fp i j B).xl q ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) (sub_add_cancel c 1) (fun m => ?_)
        (fun m => ?_) fun m => ?_) m
    · exact S.map_xl_v E (T := Fp i j B) (ι := twist.inl) (α := S.emb E) hij hι (S.emb_v E)
        (fun c _ _ h m => S.emb_xl_v E c h m) q c h m
    · exact S.map_xl_xl_v E (T := Fp i j B) (ι := twist.inl) (α := S.emb E) hij hι (S.emb_v E)
        (fun c _ _ h m => S.emb_xl_v E c h m) q c (sub_add_cancel s 2) h m
    · simp only [LinearMap.comp_apply]
      rw [S.xl_u, emb_u, emb_u, E.xl]
      refine Fp.ext ?_ ?_ ?_
      · simp [Fp.p0_xl, Fp.p0_i2, Fp.p1_i2]
      · simp [Fp.p1_xl, Fp.p0_i2, Fp.p1_i2]
      · simp [Fp.p2_xl, Fp.p2_i2]
  xr q c s s' h m := by
    refine LinearMap.congr_fun (f := S.emb E s' c ∘ₗ M'.xr q c h) (g := (Fp i j B).xr q ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) (sub_add_cancel c 1) (fun m => ?_)
        (fun m => ?_) fun m => ?_) m
    · simp only [LinearMap.comp_apply]
      rw [S.xr_v, emb_v, emb_v, E.xr]
      refine Fp.ext ?_ ?_ ?_ <;> simp [Fp.p0_xr, Fp.p1_xr, Fp.p2_xr, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0]
    · simp only [LinearMap.comp_apply]
      rw [M'.xr_xl, S.xr_v, emb_xl_v, emb_xl_v, E.xr]
      refine Fp.ext ?_ ?_ ?_ <;> simp [Fp.p0_xr, Fp.p1_xr, Fp.p2_xr, Fp.p0_i1, Fp.p1_i1, Fp.p2_i1]
    · simp only [LinearMap.comp_apply]
      rw [S.xr_u, emb_u, emb_u, E.xr]
      refine Fp.ext ?_ ?_ ?_ <;> simp [Fp.p0_xr, Fp.p1_xr, Fp.p2_xr, Fp.p0_i2, Fp.p1_i2, Fp.p2_i2]
  d s c c' h m := by
    refine LinearMap.congr_fun (f := S.emb E s c' ∘ₗ M'.d s h) (g := (Fp i j B).d ∘ₗ
      S.emb E s c) (S.hom_ext (sub_add_cancel s 2) (sub_add_cancel c 1) (fun m => ?_)
        (fun m => ?_) fun m => ?_) m
    · simp only [LinearMap.comp_apply]
      rw [S.d_v, map_add, map_smul, emb_v, emb_v, emb_u, E.d]
      refine Fp.ext ?_ ?_ ?_
      · simp [Fp.p0_d, Fp.p0_i0, Fp.p0_i2]
      · simp [Fp.p1_d, Fp.p1_i0, Fp.p1_i2]
      · simp [Fp.p2_d, Fp.p0_i0, Fp.p1_i0, Fp.p2_i0, Fp.p2_i2, smul_smul]
    · simp only [LinearMap.comp_apply]
      rw [M'.d_xl, S.d_v, map_add, map_smul, S.xl_u, map_add, map_smul, emb_xl_v, emb_xl_v, emb_u,
        E.d, E.xl]
      refine Fp.ext ?_ ?_ ?_
      · simp [Fp.p0_d, Fp.p0_i1, Fp.p0_i2]
      · simp [Fp.p1_d, Fp.p1_i1, Fp.p1_i2]
      · simp [Fp.p2_d, Fp.p0_i1, Fp.p1_i1, Fp.p2_i1, Fp.p2_i2, smul_smul]
    · simp only [LinearMap.comp_apply]
      rw [S.d_u s (sub_add_cancel c 1) h, map_neg, emb_u, emb_u, E.d]
      refine Fp.ext ?_ ?_ ?_
      · simp [Fp.p0_d, Fp.p0_i2]
      · simp [Fp.p1_d, Fp.p1_i2]
      · simp [Fp.p2_d, Fp.p0_i2, Fp.p1_i2, Fp.p2_i2]

end MulStep

end Mul

end OuterComplex

end StatementNotions.WebsterWilliamson
