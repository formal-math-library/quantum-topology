import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Torsion

/-!
# Open subsets over which a uniform system is constant

Let an open subset `V` of a scheme meet a subset `D`. Then all members of a uniform system of
sheaves are constant over `D` in an open part of `V` that meets `D`.

## Main results

* `WebsterWilliamson.IsConstantOver.preimage`: the inverse image of a subset over which a sheaf is
  constant.
* `WebsterWilliamson.IsUniform.exists_isConstantOver`: the open part of `V`.
* `WebsterWilliamson.QuotientStack.IsAtlas.exists_isConstantOver`: the same on an atlas, near a
  closed point.
-/

open CategoryTheory Opposite TensorProduct TopologicalSpace

noncomputable section

namespace WebsterWilliamson

open QuotientStack Weil

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {P Q : GeometricPoint S F}

/-- Sections on a neighbourhood `Q` of `P` that represent the stalk at `Q` represent the stalk at
`P`. -/
theorem isIso_comp_germ (a : Q ⟶ P) {N : ModuleCat.{0} R} {σ : N ⟶ K.obj.obj (op Q.scheme)}
    (h : IsIso (σ ≫ germ K (𝟙 Q))) : IsIso (σ ≫ germ K a) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have h₁ := (ConcreteCategory.isIso_iff_bijective _).1 h
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ (injective_iff_map_eq_zero _).1 h₁.1 v
      ((germ_eq_zero_iff K (𝟙 Q) _).2 ((germ_eq_zero_iff K a (σ v)).1 hv)), fun x ↦ ?_⟩
  obtain ⟨Q₁, b, s, rfl⟩ := exists_germ_eq x
  let W := IsCofiltered.min (Over.mk a) (Over.mk b)
  let c : W.left ⟶ Q := (IsCofiltered.minToLeft (Over.mk a) (Over.mk b)).left
  let d : W.left ⟶ Q₁ := (IsCofiltered.minToRight (Over.mk a) (Over.mk b)).left
  have hc : c ≫ a = W.hom := Over.w (IsCofiltered.minToLeft (Over.mk a) (Over.mk b))
  have hd : d ≫ b = W.hom := Over.w (IsCofiltered.minToRight (Over.mk a) (Over.mk b))
  obtain ⟨v, hv⟩ := h₁.2 (germ K c (K.obj.map d.1.op s))
  refine ⟨v, ?_⟩
  have h₂ : germ K c (K.obj.map c.1.op (σ v)) = germ K c (K.obj.map d.1.op s) := by
    refine Eq.trans ?_ hv
    have := germ_map K c (𝟙 Q) (σ v)
    rwa [Category.comp_id] at this
  rw [← sub_eq_zero, ← map_sub, germ_eq_zero_iff, ← germ_eq_zero_iff K W.hom, map_sub,
    sub_eq_zero] at h₂
  rw [← hc, germ_map, hc, ← hd, germ_map] at h₂
  exact h₂

/-- The inverse image of a subset over which a sheaf is constant. -/
theorem IsConstantOver.preimage {p q : LisseEtale S F} {D : Set (PrimeSpectrum p.ring)}
    (h : IsConstantOver D K) (g : q ⟶ p) : IsConstantOver (spectrumMap g ⁻¹' D) K := by
  intro P f hf hP
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let P₀ : GeometricPoint S F := ⟨p, P.value.comp (f ≫ g).algHom, by
    rw [AlgHom.comp_assoc, (f ≫ g).comp_structureMap, P.value_comp_structureMap]⟩
  obtain ⟨h₀, Q₀, a₀, σ, hσ, h₁⟩ := h P₀ (𝟙 p) .id hP
  obtain ⟨Q, a, b, e, -⟩ :=
    P.exists_lift (f ≫ g) a₀.2.1 Q₀.prime (GeometricPoint.comap_prime a₀).symm
  replace e : b ≫ a₀.1 ≫ 𝟙 p = a.1 ≫ f ≫ g :=
    (congrArg (b ≫ ·) (Category.comp_id a₀.1)).trans e.symm
  let σ' := σ ≫ K.obj.map b.op
  have h₂ {P' : GeometricPoint S F} (g' : P'.scheme ⟶ Q.scheme)
      (h : spectrumMap (g' ≫ a.1 ≫ f ≫ g) P'.prime ∈ D) : IsIso (σ' ≫ (valueTrans g').app K) := by
    have h₃ := h₁ P' (g' ≫ b) (((Category.assoc ..).trans (congrArg (g' ≫ ·) e)).symm ▸ h)
    rwa [valueTrans_comp, ← Category.assoc] at h₃
  have h₃ := h₁ Q b (e.symm ▸ Set.mem_of_eq_of_mem
    (congrArg (spectrumMap (f ≫ g)) (GeometricPoint.comap_prime a)) hP)
  have : IsIso (σ' ≫ germ K a) := isIso_comp_germ a
    ((Category.assoc σ (K.obj.map b.op) (germ K (𝟙 Q))).symm ▸ h₃)
  refine ⟨.of_surjective _ ((ConcreteCategory.isIso_iff_bijective _).1 this).2, Q, a,
    inv (σ' ≫ germ K a) ≫ σ', by simp, fun P' g' hg' ↦ ?_⟩
  have := h₂ g' hg'
  rw [Category.assoc]
  infer_instance

/-- Let an open subset `V` of a scheme meet a subset `D`. Then an open part of `V` meets `D` in a
subset over which all members of a uniform system are constant. -/
theorem IsUniform.exists_isConstantOver {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hH : IsUniform H) {p : LisseEtale S F} [IsNoetherianRing p.ring]
    {D V : Set (PrimeSpectrum p.ring)} (hV : IsOpen V) (h : (D ∩ V).Nonempty) :
    ∃ O ⊆ V, IsOpen O ∧ (D ∩ O).Nonempty ∧ ∀ m, IsConstantOver (D ∩ O) (H.obj m) := by
  -- choose an open part of `V` with the smallest closure of its intersection with `D`
  obtain ⟨Z, ⟨O, hO, hOV, h₁, hZ⟩, hZ'⟩ := exists_minimal_of_wellFoundedLT
    (fun Z : Closeds (PrimeSpectrum p.ring) ↦ ∃ O, IsOpen O ∧ O ⊆ V ∧ (D ∩ O).Nonempty ∧
      Closeds.closure (D ∩ O) = Z) ⟨_, V, hV, subset_rfl, h, rfl⟩
  subst hZ
  have h₂ : IsIrreducible (D ∩ O) := by
    refine ⟨h₁, fun U₁ U₂ hU₁ hU₂ ⟨x, hx, hx₁⟩ ⟨y, hy, hy₂⟩ ↦ ?_⟩
    have h₂ := hZ' ⟨O ∩ U₁, hO.inter hU₁, Set.inter_subset_left.trans hOV,
      ⟨x, hx.1, hx.2, hx₁⟩, rfl⟩ (closure_mono (Set.inter_subset_inter_right D
        Set.inter_subset_left)) (subset_closure hy)
    obtain ⟨z, hz₂, hz, hzO, hz₁⟩ := mem_closure_iff.1 h₂ U₂ hU₂ hy₂
    exact ⟨z, ⟨hz, hzO⟩, hz₁, hz₂⟩
  obtain ⟨U, hU, ⟨x, hx, hxU⟩, h₃⟩ := hH p (closure (D ∩ O)) isClosed_closure h₂.closure
  obtain ⟨z, hz, hzD, hzO⟩ := mem_closure_iff.1 hx U hU hxU
  exact ⟨O ∩ U, Set.inter_subset_left.trans hOV, hO.inter hU, ⟨z, hzD, hzO, hz⟩, fun m ↦
    (h₃ m).mono fun x hx ↦ ⟨subset_closure ⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra k T]
  [Algebra.FiniteType k T] {x : S.Points T}

/-- Let the points of an open substack `V` outside an open substack `U` be the zeros of `Z`. Near
one of these points in an atlas, all members of a uniform system are constant over the zeros of
`Z`. -/
theorem QuotientStack.IsAtlas.exists_isConstantOver (hx : IsAtlas x)
    {H : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hH : IsUniform H)
    {U V : OpenPart S} (h : ¬ V.1 ≤ U.1) {Z : Set (SemiInvariant S)}
    (hZ : ∀ y ∈ V.1 F, y ∉ U.1 F ↔ ∀ c ∈ Z, c.value y = 0) :
    ∃ (O : Set (PrimeSpectrum (hx.1.scheme F).ring)) (e : T →ₐ[k] F), IsOpen O ∧
      (atlasPoint F hx.1 e).prime ∈ O ∧ (atlasPoint F hx.1 e).point ∈ V.1 F ∧
      (atlasPoint F hx.1 e).point ∉ U.1 F ∧
      ∀ m, IsConstantOver (((hx.1.scheme F).toChart 0).locus Z ∩ O) (H.obj m) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let p := hx.1.scheme F
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F (F ⊗[k] T)
  have : IsJacobsonRing p.ring := isJacobsonRing_of_finiteType (A := F) (B := F ⊗[k] T)
  obtain ⟨I, hI⟩ := V.2 _ p.point
  let V' : Set (PrimeSpectrum p.ring) := (PrimeSpectrum.zeroLocus (I : Set p.ring))ᶜ
  have hV (e : T →ₐ[k] F) : (atlasPoint F hx.1 e).prime ∈ V' ↔
      (atlasPoint F hx.1 e).point ∈ V.1 F :=
    (not_congr (Ideal.map_eq_bot_iff_le_ker _).symm).trans <| Iff.trans
      ⟨(Ideal.eq_bot_or_top _).resolve_left, fun h h' ↦ bot_ne_top (h'.symm.trans h)⟩
      (hI F (atlasPoint F hx.1 e).value).symm
  have hD (e : T →ₐ[k] F) : (atlasPoint F hx.1 e).prime ∈ (p.toChart 0).locus Z ↔
      ∀ c ∈ Z, c.value (atlasPoint F hx.1 e).point = 0 :=
    forall₂_congr fun c _ ↦ (congrArg (· = 0) (c.map_value ..)).to_iff
  obtain ⟨e₀, -, -, -, h₁, h₂⟩ := hx.exists_algHom F h
  rw [← point_atlasPoint hx.1] at h₁ h₂
  obtain ⟨O, hOV, hO, h₃, h₄⟩ := hH.exists_isConstantOver (D := (p.toChart 0).locus Z) (V := V')
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
      ⟨_, (hD e₀).2 ((hZ _ h₁).1 h₂), (hV e₀).2 h₁⟩
  obtain ⟨P, hP, hP'⟩ := nonempty_inter_closedPoints h₃
    ((Chart.isClosed_locus Z _).isLocallyClosed.inter hO.isLocallyClosed)
  obtain ⟨e, rfl⟩ := exists_prime_atlasPoint_eq hx.1 P
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal P).1 hP')
  have h₅ := (hV e).1 (hOV hP.2)
  exact ⟨O, e, hO, hP.2, h₅, (hZ _ h₅).2 ((hD e).1 hP.1), h₄⟩

end WebsterWilliamson
