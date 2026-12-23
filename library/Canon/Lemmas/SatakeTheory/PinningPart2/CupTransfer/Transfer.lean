import Canon.Lemmas.SatakeTheory.PinningPart2.CupTransfer.Trace

/-!
# Corresponding maps on extensions under a Gysin class

Let `F` be exact and let the extensions of `O` be those of `O'` through a class `g` of `F O` under
`O'`, where `O` and `O'` have duality. For a natural comparison of exact functors `G` and `G'`, a
map on the extensions of `G O` and one on those of `G' O'` correspond when they agree on all pushed
extensions. Every map above corresponds to exactly one below, and every map below to one above when
the push is injective.

## Main results

* `SatakeTheory.CupTransfer.IsGysin.exists_isTrace`: a trace that generates.
* `SatakeTheory.CupTransfer.IsGysin.existsUnique_correspond`: downwards.
* `SatakeTheory.CupTransfer.IsGysin.exists_correspond`: upwards.
-/

noncomputable section

universe w t v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian LanglandsStatement

namespace SatakeTheory.CupTransfer

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [HasExt.{w} D]

/-- Composition followed by a functional on `Ext^N(O, O)` is perfect on the objects of `P`, and
these have no extensions with `O` above degree `N`. -/
structure IsPerfect (P : ObjectProperty C) (O : C) (N : ℕ) (tr : Module.Dual k (Ext O O N)) :
    Prop where
  finite : FiniteDimensional k (Ext O O N)
  bijective (M : C) (hM : P M) (i j : ℕ) (h : i + j = N) :
    Function.Bijective ((yonedaMap k O N M i j h).compr₂ tr)
  subsingleton (M : C) (hM : P M) (i : ℕ) (hi : N < i) : Subsingleton (Ext O M i)
  subsingleton' (M : C) (hM : P M) (i : ℕ) (hi : N < i) : Subsingleton (Ext M O i)

variable (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- **A Gysin class**: the extensions of `O` are those of `O'` through the class `g`, where `O` and
`O'` have duality on properties that `F` respects. -/
structure IsGysin (P : ObjectProperty C) (P' : ObjectProperty D) (O : C) (O' : D) (N N' : ℕ)
    {d : ℕ} (g : Ext O' (F.obj O) d) : Prop where
  perfect : ∃ tr, IsPerfect k P O N tr
  perfect' : ∃ tr, IsPerfect k P' O' N' tr
  source : P O
  target : P' O'
  map (M : C) (hM : P M) : P' (F.obj M)
  bijective (M : C) (l : ℕ) :
    Function.Bijective fun x : Ext O M l => g.comp (x.mapExactFunctor F) (rfl : d + l = d + l)

variable {O : C} {O' : D} {d N N' : ℕ}

/-- A class under an image generates when every class in low degree under the image of an object
of `P` comes through it. -/
def IsGenerating (P : ObjectProperty C) (N : ℕ) (τ : Ext (F.obj O) O' d) : Prop :=
  ∀ M, P M → ∀ l, l ≤ N →
    Function.Surjective fun y : Ext M O l => (y.mapExactFunctor F).comp τ (rfl : l + d = l + d)

variable {k F} {P : ObjectProperty C} {P' : ObjectProperty D}

/-- Classes in the degree of a generating class come through endomorphisms. -/
theorem IsGenerating.exists_endo {τ : Ext (F.obj O) O' d} (hτ : IsGenerating F P N τ) (hO : P O)
    (σ : Ext (F.obj O) O' d) :
    ∃ f : O ⟶ O, σ = (Ext.mk₀ (F.map f)).comp τ (zero_add d) := by
  obtain ⟨y, hy⟩ := hτ O hO 0 (Nat.zero_le _)
    (σ.comp (Ext.mk₀ (𝟙 _)) (show d + 0 = 0 + d by omega))
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  refine ⟨f, ?_⟩
  simp only [Ext.mapExactFunctor_mk₀] at hy
  have key : ∀ m (h : d + 0 = m) (h' : 0 + d = m),
      (Ext.mk₀ (F.map f)).comp τ h' = σ.comp (Ext.mk₀ (𝟙 _)) h →
      σ = (Ext.mk₀ (F.map f)).comp τ (zero_add d) := by
    rintro m h h' hu
    obtain rfl : m = d := by omega
    rw [Ext.comp_mk₀_id] at hu
    exact hu.symm
  exact key _ _ _ hy

variable {g : Ext O' (F.obj O) d}

/-- **A trace that generates.** -/
theorem IsGysin.exists_isTrace (h : IsGysin k F P P' O O' N N' g) (hN : d + N + d = N') :
    ∃ (tr : Module.Dual k (Ext O O N)) (tr' : Module.Dual k (Ext O' O' N'))
      (τ : Ext (F.obj O) O' d),
      Function.Bijective ((yonedaMap k O N O N 0 (add_zero _)).compr₂ tr) ∧
      Function.Bijective ((yonedaMap k O' N' O' N' 0 (add_zero _)).compr₂ tr') ∧
      (∀ c, tr' (pushTop (k := k) F g τ hN c) = tr c) ∧ IsGenerating F P N τ ∧
      ∀ f : O' ⟶ O', ∃ f₀ : O ⟶ O,
        τ.comp (Ext.mk₀ f) (add_zero d) = (Ext.mk₀ (F.map f₀)).comp τ (zero_add d) := by
  obtain ⟨t, ht⟩ := h.perfect
  obtain ⟨t', ht'⟩ := h.perfect'
  have := ht.finite
  obtain ⟨τ, hτ⟩ := exists_trace F g t t' hN (h.bijective _ _)
    (ht'.bijective _ (h.map O h.source) _ _ _)
  have hgen : IsGenerating F P N τ := fun M hM l hl =>
    surjective_comp_trace F g τ t t' hN hτ (q := N - l) (by omega) (h.bijective M _)
      (ht.bijective M hM _ _ _).1 (ht'.bijective _ (h.map M hM) _ _ _).2
  exact ⟨t, t', τ, ht.bijective _ h.source _ _ _, ht'.bijective _ h.target _ _ _, hτ, hgen,
    fun f => hgen.exists_endo h.source _⟩

omit [F.Linear k] in
/-- Below the degree of a Gysin class nothing maps from an image to the target. -/
theorem IsGysin.subsingleton_ext (h : IsGysin k F P P' O O' N N' g) (hN : d + N + d = N') {M : C}
    (hM : P M) {m : ℕ} (hm : m < d) : Subsingleton (Ext (F.obj M) O' m) := by
  obtain ⟨t, ht⟩ := h.perfect
  obtain ⟨t', ht'⟩ := h.perfect'
  obtain ⟨l, rfl⟩ : ∃ l, N' = d + l + m := ⟨N' - m - d, by omega⟩
  have := ht.subsingleton M hM l (by omega)
  have := (h.bijective M l).2.subsingleton
  have hb := (ht'.bijective _ (h.map M hM) (d + l) m rfl).2
  refine subsingleton_of_forall_eq 0 fun b =>
    (Module.forall_dual_apply_eq_zero_iff k b).1 fun φ => ?_
  obtain ⟨z, rfl⟩ := hb φ
  rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

section Correspond

variable (G : C ⥤ C) (G' : D ⥤ D) [G'.Additive] [PreservesFiniteLimits G']
  [PreservesFiniteColimits G'] (η : F ⋙ G' ⟶ G ⋙ F) {i : ℕ}

variable (g) in
/-- A map on the extensions of `G O` and one on those of `G' O'` correspond when the second takes
the value of the first, pushed, on every pushed extension. -/
def Correspond (hN : d + N + d = N') (φ : Ext (G.obj O) O i →ₗ[k] Ext O O N)
    (φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N') : Prop :=
  ∀ (τ : Ext (F.obj O) O' d) (b : Ext (G.obj O) O i),
    φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b)

/-- A map that commutes with the endomorphisms of the second object. -/
def IsEquivariant {A O : C} {i N : ℕ} (φ : Ext A O i →ₗ[k] Ext O O N) : Prop :=
  ∀ (f : O ⟶ O) b, φ (b.comp (Ext.mk₀ f) (add_zero i)) = (φ b).comp (Ext.mk₀ f) (add_zero N)

variable {G G' η} {hN : d + N + d = N'} {φ : Ext (G.obj O) O i →ₗ[k] Ext O O N}
  {φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N'}

/-- A correspondence seen on a generating class is one. -/
theorem correspond_of_isGenerating (hO : P O) (hφ : IsEquivariant φ) {τ : Ext (F.obj O) O' d}
    (hτ : IsGenerating F P N τ)
    (h : ∀ b, φ' (pushExt (k := k) F g τ G G' η i b) = pushTop (k := k) F g τ hN (φ b)) :
    Correspond g G G' η hN φ φ' := by
  intro σ b
  obtain ⟨f, rfl⟩ := hτ.exists_endo hO σ
  have h₁ : pushExt (k := k) F g ((Ext.mk₀ (F.map f)).comp τ (zero_add d)) G G' η i b =
      pushExt (k := k) F g τ G G' η i (b.comp (Ext.mk₀ f) (add_zero i)) := by
    simp only [pushExt, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
  have h₂ : pushTop (k := k) F g ((Ext.mk₀ (F.map f)).comp τ (zero_add d)) hN (φ b) =
      pushTop (k := k) F g τ hN ((φ b).comp (Ext.mk₀ f) (add_zero _)) := by
    simp only [pushTop, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    exact (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
  rw [h₁, h₂, h, hφ]

/-- **Every map above corresponds to exactly one below.** -/
theorem IsGysin.existsUnique_correspond (h : IsGysin k F P P' O O' N N' g)
    (hφ' : IsEquivariant φ') :
    ∃! φ : Ext (G.obj O) O i →ₗ[k] Ext O O N,
      IsEquivariant φ ∧ Correspond g G G' η hN φ φ' := by
  obtain ⟨t, t', τ, ht, ht', hτ, hgen, hend⟩ := h.exists_isTrace hN
  obtain ⟨φ, hφ, hc⟩ := exists_correspond_lower F g τ t t' G G' η ht ht' hend hN hτ φ' hφ'
  refine ⟨φ, ⟨hφ, correspond_of_isGenerating h.source hφ hgen hc⟩, fun ψ hψ =>
    LinearMap.ext fun b => ht.1 (LinearMap.ext fun u => ?_)⟩
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 u
  change t ((ψ b).comp (Ext.mk₀ f) (add_zero _)) = t ((φ b).comp (Ext.mk₀ f) (add_zero _))
  rw [← hψ.1, ← hφ, ← hτ, ← hτ, ← hψ.2 τ, ← hc]

/-- **Every map below corresponds to one above** when the push through generating classes is
injective. -/
theorem IsGysin.exists_correspond (h : IsGysin k F P P' O O' N N' g)
    (hinj : ∀ τ : Ext (F.obj O) O' d, IsGenerating F P N τ →
      Function.Injective (pushExt (k := k) F g τ G G' η i)) (hφ : IsEquivariant φ) :
    ∃ φ' : Ext (G'.obj O') O' (d + i + d) →ₗ[k] Ext O' O' N',
      IsEquivariant φ' ∧ Correspond g G G' η hN φ φ' := by
  obtain ⟨t, t', τ, ht, ht', hτ, hgen, hend⟩ := h.exists_isTrace hN
  obtain ⟨φ', hφ', hc⟩ := exists_correspond_upper F g τ t t' G G' η ht' hend hN hτ
    (hinj τ hgen) φ hφ
  exact ⟨φ', hφ', correspond_of_isGenerating h.source hφ hgen hc⟩

/-- Pushing a restricted extension is restricting the pushed one. -/
theorem pushExt_precomp [EnoughInjectives D] {H : C ⥤ C} {H' : D ⥤ D} [H'.Additive]
    [PreservesFiniteLimits H'] [PreservesFiniteColimits H'] {θ : F ⋙ H' ⟶ H ⋙ F} {ρ : G ⟶ H}
    {ρ' : G' ⟶ H'}
    (hρ : η.app O ≫ F.map (ρ.app O) = ρ'.app (F.obj O) ≫ θ.app O) (τ : Ext (F.obj O) O' d)
    (b : Ext (H.obj O) O i) :
    pushExt (k := k) F g τ G G' η i ((Ext.mk₀ (ρ.app O)).comp b (zero_add i)) =
      (Ext.mk₀ (ρ'.app O')).comp (pushExt (k := k) F g τ H H' θ i b) (zero_add _) := by
  have h := ExtExternal.mapExactFunctor_naturality ρ' g
  simp only [pushExt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ _) (Ext.mk₀ _), Ext.mk₀_comp_mk₀, hρ,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, h, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc _ _ _ (zero_add d) rfl (show 0 + d + i = d + i by omega),
    Ext.comp_assoc _ _ _ (zero_add (d + i)) rfl (show 0 + (d + i) + d = d + i + d by omega)]

/-- Pushing extensions over one restriction is restricting those pushed over a smaller one. -/
theorem pushExt_eq_comp [EnoughInjectives D] {H' : D ⥤ D} [H'.Additive] [PreservesFiniteLimits H']
    [PreservesFiniteColimits H'] {θ : F ⋙ H' ⟶ G ⋙ F} {ρ' : G' ⟶ H'}
    (hρ : η.app O = ρ'.app (F.obj O) ≫ θ.app O) (τ : Ext (F.obj O) O' d)
    (b : Ext (G.obj O) O i) :
    pushExt (k := k) F g τ G G' η i b =
      (Ext.mk₀ (ρ'.app O')).comp (pushExt (k := k) F g τ G H' θ i b) (zero_add _) := by
  refine Eq.trans ?_ (pushExt_precomp (ρ := 𝟙 G) (by simpa using hρ) τ b)
  simp

/-- **If the map above vanishes on restricted extensions, so does the one below.** -/
theorem Correspond.eq_zero_of_precomp [EnoughInjectives D] (hc : Correspond g G G' η hN φ φ')
    (h : IsGysin k F P P' O O' N N' g) (hφ : IsEquivariant φ) {H : C ⥤ C} {H' : D ⥤ D}
    [H'.Additive] [PreservesFiniteLimits H'] [PreservesFiniteColimits H'] {θ : F ⋙ H' ⟶ H ⋙ F}
    {ρ : G ⟶ H} {ρ' : G' ⟶ H'}
    (hρ : η.app O ≫ F.map (ρ.app O) = ρ'.app (F.obj O) ≫ θ.app O)
    (h0 : ∀ b', φ' ((Ext.mk₀ (ρ'.app O')).comp b' (zero_add _)) = 0) (b : Ext (H.obj O) O i) :
    φ ((Ext.mk₀ (ρ.app O)).comp b (zero_add i)) = 0 := by
  obtain ⟨t, t', τ, ht, -, hτ, -, -⟩ := h.exists_isTrace hN
  refine ht.1 (LinearMap.ext fun u => ?_)
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 u
  change t ((φ _).comp (Ext.mk₀ f) (add_zero _)) =
    t ((0 : Ext O O N).comp (Ext.mk₀ f) (add_zero _))
  rw [Ext.zero_comp, map_zero, ← hφ, ← hτ, ← hc τ, Ext.comp_assoc_of_third_deg_zero,
    pushExt_precomp hρ, h0, map_zero]

end Correspond

end SatakeTheory.CupTransfer

end
