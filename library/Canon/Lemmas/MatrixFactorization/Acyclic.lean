import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exactness from the lowest part, and lifting to a module factorisation

A finite grading of an abelian group is given by orthogonal projections.  If the two maps of a
composable pair vanishing in composition have no component below given degrees and their lowest
components are exact, the pair is exact (`exact_of_leading`).

For a projective factorisation `P` and a module factorisation `N` with a finite grading whose
lowest differential is exact and lowers the degree, it follows that every map `P → N` is null
homotopic (`ModuleFactor.homAcyclic_of_leading`).  Hence composition with a map `e : Q → N` with
such a cone is a bijection on homotopy classes of maps out of a projective factorisation
(`exists_lift`, `exists_homotopy_of_comp`), and two projective factorisations with such maps to one
module factorisation are homotopy equivalent (`exists_homotopyEquiv`).  For maps with
more structure, such as equivariant ones, the same statements are given for periodic complexes of
abelian groups (`exists_cycle_of_cone_exact`, `exists_boundary_of_cone_exact`) and for objects of a
category (`nonempty_iso_of_comp_bijective`).
-/

namespace MatrixFactorization.Perturbation

/-- Projections of a finite grading of an abelian group in the degrees `a ≤ i < b`. -/
structure FiniteGrading (A : Type*) [AddCommGroup A] where
  /-- The least degree. -/
  lo : ℤ
  /-- One more than the greatest degree. -/
  hi : ℤ
  /-- The projection on degree `i`. -/
  π : ℤ → A →+ A
  π_self : ∀ i x, π i (π i x) = π i x
  π_of_ne : ∀ {i j}, i ≠ j → ∀ x, π i (π j x) = 0
  π_eq_zero : ∀ {i}, i < lo ∨ hi ≤ i → ∀ x, π i x = 0
  sum_π : ∀ x, ∑ i ∈ Finset.Ico lo hi, π i x = x

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- An element whose components all vanish is zero. -/
theorem FiniteGrading.eq_zero (G : FiniteGrading A) {x : A} (h : ∀ i, G.π i x = 0) : x = 0 := by
  rw [← G.sum_π x]
  exact Finset.sum_eq_zero fun i _ => h i

/-- The component of a map in a given degree depends only on the components of the argument in
degrees at most the lowest one that contributes. -/
theorem FiniteGrading.map_component (G : FiniteGrading A) (G' : FiniteGrading B) (f : A →+ B)
    {t : ℤ} (hf : ∀ i j, j < i + t → ∀ x, G'.π j (f (G.π i x)) = 0) {x : A} {k : ℤ}
    (hx : ∀ i < k, G.π i x = 0) :
    (∀ j < k + t, G'.π j (f x) = 0) ∧ G'.π (k + t) (f x) = G'.π (k + t) (f (G.π k x)) := by
  have hexp : ∀ j, G'.π j (f x) = ∑ i ∈ Finset.Ico G.lo G.hi, G'.π j (f (G.π i x)) := fun j => by
    rw [← map_sum, ← map_sum, G.sum_π]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hexp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases lt_or_ge i k with hi | hi
    · rw [hx i hi, map_zero, map_zero]
    · exact hf i j (by omega) x
  · rw [hexp, Finset.sum_eq_single k]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [hx i hi, map_zero, map_zero]
      · exact hf i _ (by omega) x
    · intro hk
      rw [G.π_eq_zero (by simp only [Finset.mem_Ico] at hk; omega), map_zero, map_zero]

/-- If `g ∘ f = 0`, the maps have no component below degrees `t` and `s`, and the components of
exactly these degrees are exact, then `f` and `g` are exact. -/
theorem exact_of_leading (GA : FiniteGrading A) (GB : FiniteGrading B) (GC : FiniteGrading C)
    (f : A →+ B) (g : B →+ C) (hgf : ∀ x, g (f x) = 0) {s t : ℤ}
    (hf : ∀ i j, j < i + t → ∀ x, GB.π j (f (GA.π i x)) = 0)
    (hg : ∀ i j, j < i + s → ∀ x, GC.π j (g (GB.π i x)) = 0)
    (hex : ∀ i x, GB.π i x = x → GC.π (i + s) (g x) = 0 →
      ∃ y, GA.π (i - t) y = y ∧ GB.π i (f y) = x) :
    Function.Exact f g := by
  suffices H : ∀ (m : ℕ) (k : ℤ), GB.hi ≤ k + m → ∀ x, g x = 0 → (∀ i < k, GB.π i x = 0) →
      ∃ y, f y = x by
    refine fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := H (GB.hi - GB.lo).toNat GB.lo (by omega) x hx
        fun i hi => GB.π_eq_zero (Or.inl hi) x
      exact ⟨y, hy⟩
    · rintro ⟨y, rfl⟩
      exact hgf y
  intro m
  induction m with
  | zero =>
    intro k hk x _ hlow
    refine ⟨0, ?_⟩
    rw [map_zero, GB.eq_zero (x := x) fun i => ?_]
    rcases lt_or_ge i k with hi | hi
    · exact hlow i hi
    · exact GB.π_eq_zero (Or.inr (by omega)) x
  | succ m ih =>
    intro k hk x hx hlow
    obtain ⟨y, hy, hyx⟩ := hex k (GB.π k x) (GB.π_self k x) (by
      rw [← (GB.map_component GC g hg hlow).2, hx, map_zero])
    obtain ⟨y', hy'⟩ := ih (k + 1) (by omega) (x - f y) (by rw [map_sub, hx, hgf, sub_zero])
      fun i hi => by
        rw [map_sub]
        rcases (show i < k ∨ i = k by omega) with hi | rfl
        · rw [hlow i hi, ← hy, hf (k - t) i (by omega), sub_zero]
        · rw [hyx, sub_self]
    exact ⟨y + y', by rw [map_add, hy', add_sub_cancel]⟩

variable {A₀ A₁ B₀ B₁ : Type*} [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup B₀]
  [AddCommGroup B₁]

/-- The differential of the cone of a map of periodic complexes. -/
def coneMap (φ : A₁ →+ B₁) (dA : A₁ →+ A₀) (dB : B₀ →+ B₁) : A₁ × B₀ →+ A₀ × B₁ :=
  ((-dA).comp (AddMonoidHom.fst A₁ B₀)).prod
    (φ.comp (AddMonoidHom.fst A₁ B₀) + dB.comp (AddMonoidHom.snd A₁ B₀))

/-- If the cone of a map of periodic complexes is exact, the map is surjective on cohomology. -/
theorem exists_cycle_of_cone_exact (φ₀ : A₀ →+ B₀) (φ₁ : A₁ →+ B₁) (dA : A₀ →+ A₁)
    (dA' : A₁ →+ A₀) (dB : B₀ →+ B₁) (dB' : B₁ →+ B₀)
    (h : Function.Exact (coneMap φ₀ dA dB') (coneMap φ₁ dA' dB)) {b : B₀} (hb : dB b = 0) :
    ∃ a b', dA a = 0 ∧ b = φ₀ a + dB' b' := by
  obtain ⟨⟨a, b'⟩, e⟩ := (h (0, b)).mp (by simp [coneMap, hb])
  exact ⟨a, b', by simpa [coneMap] using congrArg Prod.fst e,
    by simpa [coneMap] using (congrArg Prod.snd e).symm⟩

/-- If the cone of a map of periodic complexes is exact, the map is injective on cohomology. -/
theorem exists_boundary_of_cone_exact (φ₀ : A₀ →+ B₀) (φ₁ : A₁ →+ B₁) (dA : A₀ →+ A₁)
    (dA' : A₁ →+ A₀) (dB : B₀ →+ B₁) (dB' : B₁ →+ B₀)
    (h : Function.Exact (coneMap φ₁ dA' dB) (coneMap φ₀ dA dB')) {a : A₀} (ha : dA a = 0)
    {b : B₁} (hb : φ₀ a = dB' b) : ∃ a', dA' a' = a := by
  obtain ⟨⟨a', b'⟩, e⟩ := (h (a, -b)).mp (by simp [coneMap, ha, hb])
  exact ⟨-a', by simpa [coneMap] using congrArg Prod.fst e⟩

open CategoryTheory in
/-- Two objects with maps to a third, composition with which is bijective on maps out of the two,
are isomorphic. -/
theorem nonempty_iso_of_comp_bijective {𝒞 : Type*} [Category 𝒞] {P Q N : 𝒞} (e : P ⟶ N)
    (e' : Q ⟶ N) (hP : Function.Injective fun f : P ⟶ P => f ≫ e)
    (hQ : Function.Injective fun f : Q ⟶ Q => f ≫ e')
    (hPQ : Function.Surjective fun f : P ⟶ Q => f ≫ e')
    (hQP : Function.Surjective fun f : Q ⟶ P => f ≫ e) : Nonempty (P ≅ Q) := by
  obtain ⟨a, ha⟩ := hPQ e
  obtain ⟨b, hb⟩ := hQP e'
  simp only at ha hb
  exact ⟨⟨a, b, hP (by simp [hb, ha]), hQ (by simp [ha, hb])⟩⟩

/-- An endomorphism squaring to a scalar that is odd for an idempotent parity, on an arbitrary
module. -/
structure ModuleFactor {R : Type*} [CommRing R] (c : R) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- The projection on the even part. -/
  P : Module.End R M
  /-- The differential. -/
  D : Module.End R M
  P_P : ∀ x, P (P x) = P x
  P_D : ∀ x, P (D x) = D x - D (P x)
  D_D : ∀ x, D (D x) = c • x

variable {R : Type*} [CommRing R] {c : R} {M M' N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N]

namespace ModuleFactor

/-- The same factorisation with the parity exchanged and the differential negated. -/
def shift (X : ModuleFactor c M) : ModuleFactor c M where
  P := 1 - X.P
  D := -X.D
  P_P x := by simp [X.P_P]
  P_D x := by simp [X.P_D]
  D_D x := by simp [X.D_D]

/-- An even map commuting with the differentials. -/
def IsHom (X : ModuleFactor c M) (Y : ModuleFactor c N) (f : M →ₗ[R] N) : Prop :=
  (∀ x, Y.P (f x) = f (X.P x)) ∧ ∀ x, Y.D (f x) = f (X.D x)

/-- An odd map. -/
def IsOdd (X : ModuleFactor c M) (Y : ModuleFactor c N) (h : M →ₗ[R] N) : Prop :=
  ∀ x, Y.P (h x) = h x - h (X.P x)

/-- Two maps are homotopic. -/
def Homotopic (X : ModuleFactor c M) (Y : ModuleFactor c N) (f g : M →ₗ[R] N) : Prop :=
  ∃ h, X.IsOdd Y h ∧ f - g = Y.D ∘ₗ h + h ∘ₗ X.D

/-- Every map from `X` or its shift to `Y` is null homotopic. -/
def HomAcyclic (X : ModuleFactor c M) (Y : ModuleFactor c N) : Prop :=
  (∀ f, X.IsHom Y f → X.Homotopic Y f 0) ∧ ∀ f, X.shift.IsHom Y f → X.shift.Homotopic Y f 0

variable {X : ModuleFactor c M} {Q : ModuleFactor c M'} {Y : ModuleFactor c N}

/-- The identity is a map of factorisations. -/
theorem isHom_id : X.IsHom X LinearMap.id :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- A composite of maps of factorisations is one. -/
theorem IsHom.comp {f : M →ₗ[R] M'} {g : M' →ₗ[R] N} (hg : Q.IsHom Y g) (hf : X.IsHom Q f) :
    X.IsHom Y (g ∘ₗ f) :=
  ⟨fun x => by simp [hg.1, hf.1], fun x => by simp [hg.2, hf.2]⟩

/-- The difference of two maps of factorisations is one. -/
theorem IsHom.sub {f g : M →ₗ[R] N} (hf : X.IsHom Y f) (hg : X.IsHom Y g) :
    X.IsHom Y (f - g) :=
  ⟨fun x => by simp [hf.1, hg.1], fun x => by simp [hf.2, hg.2]⟩

/-- A homotopy can be composed with a map on the left. -/
theorem Homotopic.comp_left {f g : M →ₗ[R] M'} {e : M' →ₗ[R] N} (he : Q.IsHom Y e)
    (h : X.Homotopic Q f g) : X.Homotopic Y (e ∘ₗ f) (e ∘ₗ g) := by
  obtain ⟨h, hodd, hfg⟩ := h
  refine ⟨e ∘ₗ h, fun x => by simp [he.1, hodd x], ?_⟩
  rw [← LinearMap.comp_sub, hfg]
  ext x
  simp [he.2]

/-- Homotopy is transitive. -/
theorem Homotopic.trans {f g k : M →ₗ[R] N} (h₁ : X.Homotopic Y f g) (h₂ : X.Homotopic Y g k) :
    X.Homotopic Y f k := by
  obtain ⟨h, hodd, hfg⟩ := h₁
  obtain ⟨h', hodd', hgk⟩ := h₂
  refine ⟨h + h', fun x => by simp [hodd x, hodd' x]; abel, ?_⟩
  rw [← sub_add_sub_cancel f g k, hfg, hgk, LinearMap.comp_add, LinearMap.add_comp]
  abel

/-- Every even map from a projective factorisation commuting with the differentials is null
homotopic when the target has a finite grading in which the lowest component of its differential
has negative degree `t` and is exact. -/
theorem exists_homotopy_of_leading [Module.Projective R M] (G : FiniteGrading N)
    (hlin : ∀ i (r : R) x, G.π i (r • x) = r • G.π i x) (hP : ∀ i x, G.π i (Y.P x) = Y.P (G.π i x))
    {t : ℤ} (ht : t < 0) (hD : ∀ i j, j < i + t → ∀ x, G.π j (Y.D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (Y.D x) = 0 →
      ∃ y, G.π i (Y.D (G.π (i - t) y)) = x)
    {f : M →ₗ[R] N} (hf : X.IsHom Y f) : X.Homotopic Y f 0 := by
  let πl : ℤ → Module.End R N := fun i =>
    { toFun := G.π i, map_add' := (G.π i).map_add, map_smul' := hlin i }
  -- the graded groups of even and of odd maps
  let S : Bool → AddSubgroup (M →ₗ[R] N) := fun b =>
    { carrier := {h | ∀ x, Y.P (h x) = if b then h (X.P x) else h x - h (X.P x)}
      zero_mem' := fun x => by cases b <;> simp
      add_mem' := fun {h k} hh hk x => by cases b <;> simp_all; abel
      neg_mem' := fun {h} hh x => by cases b <;> simp_all; abel }
  let GS : ∀ b, FiniteGrading (S b) := fun b =>
    { lo := G.lo
      hi := G.hi
      π := fun i =>
        { toFun := fun h => ⟨πl i ∘ₗ h.1, fun x => by
            have := h.2 x
            cases b <;> simp_all [πl, ← hP, map_sub]⟩
          map_zero' := by ext; simp [πl]
          map_add' := fun h k => by ext; simp [πl] }
      π_self := fun i h => by ext x; exact G.π_self i _
      π_of_ne := fun {i j} hij h => by ext x; exact G.π_of_ne hij _
      π_eq_zero := fun {i} hi h => by ext x; exact G.π_eq_zero hi _
      sum_π := fun h => by ext x; simpa [LinearMap.sum_apply, πl] using G.sum_π (h.1 x) }
  let δ₁ : S false →+ S true :=
    { toFun := fun h => ⟨Y.D ∘ₗ h.1 + h.1 ∘ₗ X.D, fun x => by
        have h1 := h.2 x; have h2 := h.2 (X.D x)
        simp only [Bool.false_eq_true, if_false] at h1 h2
        simp only [if_true, LinearMap.add_apply, LinearMap.comp_apply, map_add, Y.P_D, h1, h2,
          X.P_D, map_sub]
        abel⟩
      map_zero' := by ext; simp
      map_add' := fun h k => by ext; simp; abel }
  let δ₀ : S true →+ S false :=
    { toFun := fun h => ⟨Y.D ∘ₗ h.1 - h.1 ∘ₗ X.D, fun x => by
        have h1 := h.2 x; have h2 := h.2 (X.D x)
        simp only [if_true] at h1 h2
        simp only [Bool.false_eq_true, if_false, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
          Y.P_D, h1, h2, X.P_D]
        abel⟩
      map_zero' := by ext; simp
      map_add' := fun h k => by ext; simp; abel }
  have hlow : ∀ (i j : ℤ), j < i + t → ∀ (h : M →ₗ[R] N) x,
      G.π j (Y.D (G.π i (h x))) = 0 ∧ G.π j (G.π i (h (X.D x))) = 0 :=
    fun i j hij h x => ⟨hD i j hij _, G.π_of_ne (by omega) _⟩
  have hexact : Function.Exact δ₁ δ₀ := by
    refine exact_of_leading (GS false) (GS true) (GS false) δ₁ δ₀ (fun h => ?_) (s := t) (t := t)
      (fun i j hij h => ?_) (fun i j hij h => ?_) (fun i h hh hδ => ?_)
    · ext x
      simp [δ₀, δ₁, X.D_D, Y.D_D]; abel
    · ext x
      have := hlow i j hij h.1 x
      simp [GS, δ₁, πl, this.1, this.2]
    · ext x
      have := hlow i j hij h.1 x
      simp [GS, δ₀, πl, this.1, this.2]
    · -- lift through the lowest component of the differential
      have hh' : ∀ x, G.π i (h.1 x) = h.1 x := fun x =>
        LinearMap.congr_fun (congrArg Subtype.val hh) x
      let L : Module.End R N := πl i ∘ₗ Y.D ∘ₗ πl (i - t)
      have hle : LinearMap.range h.1 ≤ LinearMap.range L := by
        rintro _ ⟨x, rfl⟩
        refine hex i _ (hh' x) ?_
        have := LinearMap.congr_fun (congrArg Subtype.val hδ) x
        have h0 : G.π (i + t) (h.1 (X.D x)) = 0 := by
          rw [← hh', G.π_of_ne (by omega)]
        simpa [GS, δ₀, πl, h0] using this
      obtain ⟨k, hk⟩ := Module.projective_lifting_property L.rangeRestrict
        ((Submodule.inclusion hle) ∘ₗ h.1.rangeRestrict) L.surjective_rangeRestrict
      have hk' : ∀ x, G.π i (Y.D (G.π (i - t) (k x))) = h.1 x := fun x =>
        congrArg Subtype.val (LinearMap.congr_fun hk x)
      let k' : M →ₗ[R] N := πl (i - t) ∘ₗ
        (Y.P ∘ₗ k ∘ₗ (1 - X.P) + (1 - Y.P) ∘ₗ k ∘ₗ X.P)
      refine ⟨⟨k', fun x => ?_⟩, ?_, ?_⟩
      · simp [k', πl, ← hP, Y.P_P, X.P_P]
      · ext x; exact G.π_self _ _
      · ext x
        have h1 := h.2 x
        simp only [if_true] at h1
        have hne : G.π i (k' (X.D x)) = 0 := G.π_of_ne (by omega) _
        have hQ : ∀ y, G.π i (Y.D (G.π (i - t) (Y.P y))) =
            G.π i (Y.D (G.π (i - t) y)) - Y.P (G.π i (Y.D (G.π (i - t) y))) := fun y => by
          rw [← hP i, Y.P_D, map_sub, sub_sub_cancel, ← hP]
        show G.π i (Y.D (k' x) + k' (X.D x)) = h.1 x
        rw [map_add, hne, add_zero]
        simp [k', πl, hQ, hk', X.P_P, h.2 (X.P x), h1]
  obtain ⟨⟨h, hodd⟩, hh⟩ := (hexact ⟨f, fun x => by simpa using hf.1 x⟩).mp
    (by ext x; simp [δ₀, hf.2])
  refine ⟨h, fun x => by simpa using hodd x, ?_⟩
  rw [sub_zero]
  exact (congrArg Subtype.val hh).symm

/-- A projective factorisation has no maps up to homotopy into a module factorisation with a
finite grading whose lowest differential is exact and of negative degree. -/
theorem homAcyclic_of_leading [Module.Projective R M] (G : FiniteGrading N)
    (hlin : ∀ i (r : R) x, G.π i (r • x) = r • G.π i x) (hP : ∀ i x, G.π i (Y.P x) = Y.P (G.π i x))
    {t : ℤ} (ht : t < 0) (hD : ∀ i j, j < i + t → ∀ x, G.π j (Y.D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (Y.D x) = 0 →
      ∃ y, G.π i (Y.D (G.π (i - t) y)) = x) :
    X.HomAcyclic Y :=
  ⟨fun _ hf => exists_homotopy_of_leading G hlin hP ht hD hex hf,
    fun _ hf => exists_homotopy_of_leading G hlin hP ht hD hex hf⟩

/-- The cone of a map of factorisations. -/
def cone (Q : ModuleFactor c M') (Y : ModuleFactor c N) (e : M' →ₗ[R] N) (he : Q.IsHom Y e) :
    ModuleFactor c (M' × N) where
  P := (1 - Q.P).prodMap Y.P
  D := ((-Q.D) ∘ₗ LinearMap.fst R M' N).prod (e ∘ₗ LinearMap.fst R M' N +
    Y.D ∘ₗ LinearMap.snd R M' N)
  P_P x := by ext <;> simp [Q.P_P, Y.P_P]
  P_D x := by ext <;> simp [Q.P_D, Y.P_D, he.1]; abel
  D_D x := by ext <;> simp [Q.D_D, Y.D_D, he.2]

variable {e : M' →ₗ[R] N} {he : Q.IsHom Y e}

/-- Maps lift up to homotopy along a map with acyclic cone. -/
theorem exists_lift (hX : X.HomAcyclic (cone Q Y e he)) {g : M →ₗ[R] N} (hg : X.IsHom Y g) :
    ∃ a, X.IsHom Q a ∧ X.Homotopic Y g (e ∘ₗ a) := by
  obtain ⟨h, hodd, hh⟩ := hX.1 ((LinearMap.inr R M' N) ∘ₗ g)
    ⟨fun x => by simp [cone, hg.1], fun x => by simp [cone, hg.2]⟩
  refine ⟨LinearMap.fst R M' N ∘ₗ h, ⟨fun x => ?_, fun x => ?_⟩,
    LinearMap.snd R M' N ∘ₗ h, fun x => ?_, ?_⟩
  · have h1 := congrArg Prod.fst (hodd x)
    simpa [cone] using h1
  · have h1 := congrArg Prod.fst (LinearMap.congr_fun hh x)
    simp only [cone, sub_zero, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.add_apply,
      Prod.fst_add, LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply,
      LinearMap.fst_apply] at h1
    exact (neg_add_eq_zero.mp h1.symm)
  · simpa [cone] using congrArg Prod.snd (hodd x)
  · ext x
    have h2 := congrArg Prod.snd (LinearMap.congr_fun hh x)
    simp [cone] at h2
    simp [h2]; abel

/-- A map whose composite with a map with acyclic cone is null homotopic is null homotopic. -/
theorem exists_homotopy_of_comp (hX : X.HomAcyclic (cone Q Y e he)) {a : M →ₗ[R] M'}
    (ha : X.IsHom Q a) (hea : X.Homotopic Y (e ∘ₗ a) 0) : X.Homotopic Q a 0 := by
  obtain ⟨b, hb, hab⟩ := hea
  rw [sub_zero] at hab
  have hab' : ∀ x, e (a x) = Y.D (b x) + b (X.D x) := fun x => LinearMap.congr_fun hab x
  obtain ⟨h, hodd, hh⟩ := hX.2 (a.prod (-b))
    ⟨fun x => by ext <;> simp [cone, shift, ha.1, hb x],
      fun x => by ext <;> simp [cone, shift, ha.2, hab']⟩
  refine ⟨-(LinearMap.fst R M' N ∘ₗ h), fun x => ?_, ?_⟩
  · have := congrArg Prod.fst (hodd x)
    simp [cone, shift] at this ⊢
    rw [← this]
    abel
  · ext x
    have := congrArg Prod.fst (LinearMap.congr_fun hh x)
    simp [cone, shift] at this
    simp [this]

/-- Lifts of two maps through each other compose to a map that, followed by the first, is homotopic
to it. -/
theorem homotopic_comp_of_lifts {u : M →ₗ[R] N} {v : M' →ₗ[R] N} {p : M →ₗ[R] M'}
    {q : M' →ₗ[R] M} (hp : X.IsHom Q p) (hu : X.Homotopic Y u (v ∘ₗ p))
    (hv : Q.Homotopic Y v (u ∘ₗ q)) : X.Homotopic Y (u ∘ₗ (q ∘ₗ p)) u := by
  obtain ⟨s, hs, hus⟩ := hu
  obtain ⟨r, hr, hvr⟩ := hv
  refine ⟨-s - r ∘ₗ p, fun x => by simp [hs x, hr (p x), hp.1]; abel, ?_⟩
  ext x
  have h1 : u x - v (p x) = Y.D (s x) + s (X.D x) := LinearMap.congr_fun hus x
  have h2 : v (p x) - u (q (p x)) = Y.D (r (p x)) + r (Q.D (p x)) :=
    LinearMap.congr_fun hvr (p x)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply,
    map_sub, map_neg, ← hp.2]
  calc u (q (p x)) - u x = -(u x - v (p x)) - (v (p x) - u (q (p x))) := by abel
    _ = _ := by rw [h1, h2]; abel

/-- Two factorisations with maps to one module factorisation, both with cones acyclic for maps out
of the two, are homotopy equivalent. -/
theorem exists_homotopyEquiv {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {Q' : ModuleFactor c M''} {e' : M'' →ₗ[R] N} {he' : Q'.IsHom Y e'}
    (h₁ : Q.HomAcyclic (cone Q Y e he)) (h₂ : Q'.HomAcyclic (cone Q Y e he))
    (h₁' : Q.HomAcyclic (cone Q' Y e' he')) (h₂' : Q'.HomAcyclic (cone Q' Y e' he')) :
    ∃ (a : M' →ₗ[R] M'') (b : M'' →ₗ[R] M'), Q.IsHom Q' a ∧ Q'.IsHom Q b ∧
      Q.Homotopic Q (b ∘ₗ a) LinearMap.id ∧ Q'.Homotopic Q' (a ∘ₗ b) LinearMap.id := by
  obtain ⟨a, ha, hea⟩ := exists_lift h₁' he
  obtain ⟨b, hb, heb⟩ := exists_lift h₂ he'
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · obtain ⟨h, hh, e1⟩ := exists_homotopy_of_comp h₁ ((hb.comp ha).sub isHom_id) (by
      obtain ⟨s, hs, e2⟩ := homotopic_comp_of_lifts ha hea heb
      exact ⟨s, hs, by rw [sub_zero, LinearMap.comp_sub, ← e2]; simp⟩)
    exact ⟨h, hh, by simpa using e1⟩
  · obtain ⟨h, hh, e1⟩ := exists_homotopy_of_comp h₂' ((ha.comp hb).sub isHom_id) (by
      obtain ⟨s, hs, e2⟩ := homotopic_comp_of_lifts hb heb hea
      exact ⟨s, hs, by rw [sub_zero, LinearMap.comp_sub, ← e2]; simp⟩)
    exact ⟨h, hh, by simpa using e1⟩

end ModuleFactor

end MatrixFactorization.Perturbation
