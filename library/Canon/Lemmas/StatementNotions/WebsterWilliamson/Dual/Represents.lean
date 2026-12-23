import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Constructible

/-!
# Sections that represent the sections near a subset

Let a sheaf be constant over a closed subset of a scheme. Then near every point over the subset
every section is equal to exactly one section in a finite module of sections.

## Main definitions

* `WebsterWilliamson.RepresentsOver K D σ`: the sections in the image of `σ` represent the sections
  near the points over `D`.

## Main results

* `WebsterWilliamson.representsOver_of_isIso`: sections that give isomorphisms with the stalks.
* `WebsterWilliamson.RepresentsOver.existsUnique`: the sections on the charts.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]
  (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {p : LisseEtale S F}
  (D : Set (PrimeSpectrum p.ring)) {N : ModuleCat.{0} R} (σ : N ⟶ K.obj.obj (op p))

/-- Near every point over the subset `D` of a scheme, every section is equal to exactly one section
in the image of `σ`. -/
def RepresentsOver : Prop :=
  ∀ (q : LisseEtale S F) (g : q ⟶ p) (T : PrimeSpectrum q.ring), Weil.spectrumMap g T ∈ D →
    ∀ t : K.obj.obj (op q), ∃! v : N, Weil.VanishesAt K (t - K.obj.map g.op (σ v)) T

variable {K D σ}

theorem RepresentsOver.comp {q : LisseEtale S F} (h : RepresentsOver K D σ) (g : q ⟶ p) :
    RepresentsOver K (Weil.spectrumMap g ⁻¹' D) (σ ≫ K.obj.map g.op) := fun r f T hT t ↦ by
  have e (v : N) : K.obj.map f.op ((σ ≫ K.obj.map g.op) v) = K.obj.map (f ≫ g).op (σ v) :=
    congr($(K.obj.map_comp g.op f.op) (σ v)).symm
  simp only [e]
  exact h r (f ≫ g) T hT t

variable [IsAlgClosure k F]

/-- Sections that give isomorphisms with the stalks at the points over a closed subset represent the
sections near it. -/
theorem representsOver_of_isIso (hD : IsClosed D)
    (h : ∀ (P : GeometricPoint S F) (g : P.scheme ⟶ p), Weil.spectrumMap g P.prime ∈ D →
      IsIso (σ ≫ (valueTrans g).app K)) : RepresentsOver K D σ := fun q g T hT t ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have key {q : LisseEtale S F} (g : q ⟶ p) {T : PrimeSpectrum q.ring}
      (hT : Weil.spectrumMap g T ∈ D) : ∃ (z : q.ring →ₐ[k] F) (hz : z.comp q.structureMap =
        AlgHom.id k F), T ⤳ GeometricPoint.prime ⟨q, z, hz⟩ ∧
          Weil.spectrumMap g (GeometricPoint.prime ⟨q, z, hz⟩) ∈ D := by
    obtain ⟨z, hz, hz'⟩ := q.exists_value T
    have h₁ : T ⤳ GeometricPoint.prime ⟨q, z, hz⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).1 fun a ha ↦ hz' a ha
    exact ⟨z, hz, h₁, hD.stableUnderSpecialization (h₁.map (Weil.spectrumMap g).continuous) hT⟩
  obtain ⟨z, hz, h₁, h₂⟩ := key g hT
  let P : GeometricPoint S F := ⟨q, z, hz⟩
  have := h P g h₂
  obtain ⟨v, hv⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2 (germ K (𝟙 P) t)
  have h₃ : Weil.VanishesAt K (t - K.obj.map g.op (σ v)) P.prime :=
    (germ_eq_zero_iff K (𝟙 P) _).1 ((map_sub (germ K (𝟙 P)).hom _ _).trans (sub_eq_zero.2 hv.symm))
  have h₃ := h₁.mem_open (isOpen_setOf_vanishesAt _) h₃
  refine ⟨v, h₃, fun v' hv' ↦ ?_⟩
  have h₄ := (Weil.vanishing K T).sub_mem h₃ hv'
  rw [sub_sub_sub_cancel_left, ← map_sub, ← map_sub] at h₄
  obtain ⟨r, f, hf, ⟨T', hT'⟩, h₄⟩ := h₄
  obtain ⟨z', hz', -, h₅⟩ := key (f ≫ g) (T := T') (by
    have hT' : Weil.spectrumMap f T' = T := hT'
    change Weil.spectrumMap g (Weil.spectrumMap f T') ∈ D
    rwa [hT'])
  let P' : GeometricPoint S F := ⟨r, z', hz'⟩
  have := h P' (f ≫ g) h₅
  rw [← sub_eq_zero]
  refine ((ConcreteCategory.isIso_iff_bijective _).1 this).1 ?_
  refine (congrArg (germ K (𝟙 P')) (congr($(K.obj.map_comp g.op f.op) (σ (v' - v))))).trans ?_
  exact (congrArg (germ K (𝟙 P')) h₄).trans ((map_zero _).trans (map_zero _).symm)

end

section Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {G : Charts.WeilSheaf S F R} {p q : Chart S F}

theorem VanishesAt.map (f : p ⟶ q) {s : G.obj.obj (op q)} {T : PrimeSpectrum p.ring}
    (h : VanishesAt G s (T.comap f.algHom.toRingHom)) : VanishesAt G (G.obj.map f.op s) T := by
  obtain ⟨r, g, hg, ⟨Q, hQ⟩, h⟩ := h
  obtain ⟨r', g', f', T', hg', e, hT, -⟩ := hg.exists_pullback (f := f) T Q hQ.symm
  refine ⟨r', g', hg', ⟨T', hT⟩, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e, op_comp, Functor.map_comp]
  exact (congrArg (G.obj.map f'.op) h).trans (map_zero _)

theorem vanishesAt_map_iff (f : p ⟶ q) [IsIso f] (s : G.obj.obj (op q)) (T : PrimeSpectrum p.ring) :
    VanishesAt G (G.obj.map f.op s) T ↔ VanishesAt G s (T.comap f.algHom.toRingHom) := by
  refine ⟨fun h ↦ ?_, .map f⟩
  have h₁ : (T.comap f.algHom.toRingHom).comap (inv f).algHom.toRingHom = T := by
    have := congrArg Chart.Hom.algHom (IsIso.hom_inv_id f)
    exact congrArg (fun a : p.ring →ₐ[k] p.ring ↦ T.comap a.toRingHom) this
  have h₂ := VanishesAt.map (inv f) (s := G.obj.map f.op s) (T := T.comap f.algHom.toRingHom)
    (by rwa [h₁])
  rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, IsIso.inv_hom_id, op_id,
    CategoryTheory.Functor.map_id] at h₂

variable (G) in
/-- The sections on a chart that vanish near a point. -/
def vanishing (T : PrimeSpectrum p.ring) : Submodule R (G.obj.obj (op p)) where
  carrier := {s | VanishesAt G s T}
  add_mem' {s t} := by
    rintro ⟨q, f, hf, ⟨Q, rfl⟩, h⟩ ht
    obtain ⟨r, g, hg, hQ, h'⟩ := ht.map f
    refine ⟨r, g ≫ f, hg.comp hf, ?_, ?_⟩
    · obtain ⟨T, rfl⟩ := hQ
      exact ⟨T, rfl⟩
    · rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, map_add, h, zero_add, h']
  zero_mem' := ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, map_zero _⟩
  smul_mem' r s := fun ⟨q, f, hf, hT, h⟩ ↦ ⟨q, f, hf, hT, by rw [map_smul, h, smul_zero]⟩

theorem isOpen_setOf_vanishesAt_chart (s : G.obj.obj (op p)) : IsOpen {T | VanishesAt G s T} := by
  refine isOpen_iff_forall_mem_open.2 fun T ⟨q, f, hf, hT, hs⟩ ↦
    ⟨_, ?_, (Chart.IsEtale.isOpenMap_comap hf).isOpen_range, hT⟩
  rintro _ ⟨T', rfl⟩
  exact ⟨q, f, hf, ⟨T', rfl⟩, hs⟩

/-- Near every point of a chart over the subset `D`, every section is equal to exactly one section
in the image of `σ`. -/
theorem RepresentsOver.existsUnique {p : LisseEtale S F} {D : Set (PrimeSpectrum p.ring)}
    {N : ModuleCat.{0} R} {m : ℕ} {σ : N ⟶ G.obj.obj (op (p.toChart m))}
    (h : RepresentsOver (levelSheaf G m) D σ) {q : Chart S F} (x : q ⟶ p.toChart m)
    (hx : q.level = m) {T : PrimeSpectrum q.ring} (hT : T.comap x.algHom.toRingHom ∈ D)
    (t : G.obj.obj (op q)) : ∃! v : N, VanishesAt G (t - G.obj.map x.op (σ v)) T := by
  subst hx
  have := Chart.isIso_toScheme (p := q) (i := q.level) x.power rfl
  let e : q ⟶ (q.scheme x.power).toChart q.level := q.toScheme x.power le_rfl
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (G.obj.map e.op)).2 t
  let t' : (levelSheaf G q.level).obj.obj (op (q.scheme x.power)) := t
  have key (v : N) : VanishesAt G (G.obj.map e.op t - G.obj.map x.op (σ v)) T ↔
      Weil.VanishesAt (levelSheaf G q.level)
        (t' - (levelSheaf G q.level).obj.map (Chart.ofScheme x rfl).op (σ v)) T := by
    have h₁ : G.obj.map x.op (σ v) =
        G.obj.map e.op (G.obj.map (chartMap (Chart.ofScheme x rfl) le_rfl).op (σ v)) :=
      Chart.map_toScheme (G.obj ⋙ forget _) x rfl (σ v)
    rw [h₁, ← map_sub, vanishesAt_map_iff]
    exact (vanishesAt_levelSheaf_iff _ _).symm
  simp only [key]
  exact h (q.scheme x.power) (Chart.ofScheme x rfl) T hT t'

end Charts

end WebsterWilliamson
