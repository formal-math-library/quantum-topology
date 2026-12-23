import Canon.Lemmas.ComplementaryLemmas.EtaleSubcover
import Canon.Lemmas.EtaleDuality.Noetherian.AffineSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods
import Canon.Lemmas.WeightDuality.SmallRestriction
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf

/-!
# Constructible Weil sheaves on small étale sites

The members of a constructible `ℓ`-adic Weil sheaf are noetherian sheaves on the small étale sites
of the schemes over the stack.

## Main results

* `WeightDuality.isNoetherianObject_toSmall`
-/

open CategoryTheory Opposite AlgebraicGeometry WebsterWilliamson QuotientStack LisseEtale Topology
open EtaleDuality.AffineEtale TopologicalSpace

noncomputable section

attribute [local instance] QuotientStack.smallAlgebra

namespace WeightDuality

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] {p : LisseEtale S F}
  {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}

/-- Finitely many sections over étale schemes give all sections near the points over `Z`. -/
def HasSections (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))
    (Z : Set (PrimeSpectrum p.ring)) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (q : ι → p.spectrum.AffineEtale)
    (t : ∀ i, K.obj.obj (op ((smallToLisse p).obj (q i)))),
    ∀ (U : p.spectrum.AffineEtale) (s : K.obj.obj (op ((smallToLisse p).obj U)))
      (w : PrimeSpectrum (ring U)), w.comap (algebraMap p.ring (ring U)) ∈ Z →
        ∃ (Y : p.spectrum.AffineEtale) (f : Y ⟶ U),
          w ∈ Set.range (PrimeSpectrum.comap (ringMap f).hom) ∧ ∃ (i : ι) (g : Y ⟶ q i),
            K.obj.map ((smallToLisse p).map f).op s = K.obj.map ((smallToLisse p).map g).op (t i)

theorem hasSections_empty : HasSections K (∅ : Set (PrimeSpectrum p.ring)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, fun _ _ _ h ↦ h.elim⟩

theorem HasSections.mono {Z Z' : Set (PrimeSpectrum p.ring)} (h : Z ⊆ Z') (hZ : HasSections K Z') :
    HasSections K Z := by
  obtain ⟨ι, hι, q, t, hZ⟩ := hZ
  exact ⟨ι, hι, q, t, fun U s w hw ↦ hZ U s w (h hw)⟩

theorem HasSections.union {Z Z' : Set (PrimeSpectrum p.ring)} (hZ : HasSections K Z)
    (hZ' : HasSections K Z') : HasSections K (Z ∪ Z') := by
  obtain ⟨ι, _, q, t, hZ⟩ := hZ
  obtain ⟨ι', _, q', t', hZ'⟩ := hZ'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim q q', Sum.rec t t', fun U s w hw ↦ ?_⟩
  rcases hw with hw | hw
  · obtain ⟨Y, f, hf, i, g, h⟩ := hZ U s w hw
    exact ⟨Y, f, hf, .inl i, g, h⟩
  · obtain ⟨Y, f, hf, i, g, h⟩ := hZ' U s w hw
    exact ⟨Y, f, hf, .inr i, g, h⟩

/-- Where a sheaf is locally constant with finite stalks, finitely many sections suffice near every
point. -/
theorem exists_hasSections {Z : Set (PrimeSpectrum p.ring)} (hZ : Weil.IsLocallyConstantOn K Z)
    {P : PrimeSpectrum p.ring} (hP : P ∈ Z) : ∃ W ∈ 𝓝[Z] P, HasSections K W := by
  obtain ⟨q, f, hf, hPq, V, _, hV⟩ := hZ P hP
  obtain ⟨q', ⟨e⟩⟩ := exists_iso_ofSmall (Y := Over.mk f) hf
  have hmap {X Y Z : LisseEtale S F} (f : X ⟶ Y) (g : Y ⟶ Z) (s : K.obj.obj (op Z)) :
      K.obj.map f.op (K.obj.map g.op s) = K.obj.map (f ≫ g).op s :=
    congr($(K.obj.map_comp g.op f.op) s).symm
  refine ⟨Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∩ Z,
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds ?_) self_mem_nhdsWithin, V, inferInstance,
    fun _ ↦ q', fun v ↦ K.obj.map e.inv.left.op v.1, fun U s w hw ↦ ?_⟩
  · exact (ComplementaryLemmas.isOpenMap_comap_of_etale hf).isOpen_range.mem_nhds hPq
  obtain ⟨⟨Q, hQ⟩, hw⟩ := hw
  let a : (smallToLisse p).obj U ⟶ p := ((ofSmall p).obj U).hom
  obtain ⟨r, h', f', T, hh', e₁, hT, hTQ⟩ := hf.exists_pullback (f := a) w Q hQ.symm
  have hf' : IsEtale f' := .of_comp hf (e₁ ▸ hh'.comp (isEtale_ofSmall_hom U))
  obtain ⟨v, hv, -⟩ := hV r f' hf' (K.obj.map h'.op s) T (by
    change PrimeSpectrum.comap f.algHom.toRingHom (PrimeSpectrum.comap f'.algHom.toRingHom T) ∈ Z
    rwa [hTQ, hQ])
  obtain ⟨r', b, hb, ⟨T', hT'⟩, h₀⟩ := hv
  rw [map_sub, sub_eq_zero, hmap, hmap] at h₀
  obtain ⟨Y, ⟨i⟩⟩ := exists_iso_ofSmall (Y := Over.mk ((b ≫ h') ≫ a))
    ((hb.comp hh').comp (isEtale_ofSmall_hom U))
  let g₁ : Over.mk ((b ≫ h') ≫ a) ⟶ (ofSmall p).obj U := Over.homMk (b ≫ h')
  let g₂ : Over.mk ((b ≫ h') ≫ a) ⟶ Over.mk f := Over.homMk (b ≫ f') <|
    (Category.assoc b f' f).trans ((congrArg (b ≫ ·) e₁.symm).trans (Category.assoc b h' a).symm)
  obtain ⟨y₁, hy₁⟩ := (ofSmall p).map_surjective (i.inv ≫ g₁)
  obtain ⟨y₂, hy₂⟩ := (ofSmall p).map_surjective (i.inv ≫ g₂ ≫ e.hom)
  have h₁ : i.hom ≫ (ofSmall p).map y₁ = g₁ := by rw [hy₁, i.hom_inv_id_assoc]
  have h₂ : (ofSmall p).map y₂ ≫ e.inv = i.inv ≫ g₂ :=
    e.comp_inv_eq.2 (hy₂.trans (Category.assoc _ _ _).symm)
  refine ⟨Y, y₁, ⟨T'.comap (functionMap i.hom), ?_⟩, v, y₂, ?_⟩
  · refine (congrArg (PrimeSpectrum.comap · T') (congrArg functionMap h₁)).trans ?_
    change PrimeSpectrum.comap h'.algHom.toRingHom (PrimeSpectrum.comap b.algHom.toRingHom T') = w
    rw [hT', hT]
  · have h₃ : (smallToLisse p).map y₁ = i.inv.left ≫ b ≫ h' := congrArg Over.Hom.left hy₁
    have h₄ : (smallToLisse p).map y₂ ≫ e.inv.left = i.inv.left ≫ b ≫ f' :=
      congrArg Over.Hom.left h₂
    exact (congrArg (fun f ↦ K.obj.map f.op s) h₃).trans ((hmap i.inv.left (b ≫ h') s).symm.trans
      ((congrArg (K.obj.map i.inv.left.op) h₀).trans ((hmap i.inv.left (b ≫ f') v.1).trans
        ((congrArg (fun f ↦ K.obj.map f.op v.1) h₄.symm).trans (hmap _ e.inv.left v.1).symm))))

/-- Finitely many sections suffice, if the sheaf is generically locally constant. -/
theorem hasSections_univ [NoetherianSpace (PrimeSpectrum p.ring)]
    (hK : ∀ Z : Set (PrimeSpectrum p.ring), IsClosed Z → IsIrreducible Z →
      ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Weil.IsLocallyConstantOn K (Z ∩ U)) :
    HasSections K (Set.univ : Set (PrimeSpectrum p.ring)) := by
  suffices ∀ Z : Closeds (PrimeSpectrum p.ring), HasSections K (Z : Set (PrimeSpectrum p.ring)) from
    this ⊤
  intro Z
  induction Z using WellFoundedLT.induction with | ind Z ih => ?_
  by_cases hZ : IsIrreducible (Z : Set (PrimeSpectrum p.ring))
  · obtain ⟨U, hU, ⟨P, hP, hPU⟩, h⟩ := hK Z Z.isClosed hZ
    have h₁ : HasSections K ((Z : Set (PrimeSpectrum p.ring)) ∩ U) :=
      (NoetherianSpace.isCompact _).induction_on (p := HasSections K) hasSections_empty
        (fun _ _ ↦ HasSections.mono) (fun _ _ ↦ HasSections.union) fun P ↦ exists_hasSections h
    have h₂ := ih ⟨Z \ U, Z.isClosed.sdiff hU⟩ ⟨Set.sdiff_subset, fun h ↦ (h hP).2 hPU⟩
    exact (h₁.union h₂).mono (Set.inter_union_sdiff _ _).ge
  · obtain h₀ | h₀ := (Z : Set (PrimeSpectrum p.ring)).eq_empty_or_nonempty
    · rw [h₀]
      exact hasSections_empty
    have h₁ : ¬IsPreirreducible (Z : Set (PrimeSpectrum p.ring)) := fun h ↦ hZ ⟨h₀, h⟩
    simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at h₁
    obtain ⟨z₁, z₂, hz₁, hz₂, h, hz₁', hz₂'⟩ := h₁
    lift z₁ to Closeds (PrimeSpectrum p.ring) using hz₁
    lift z₂ to Closeds (PrimeSpectrum p.ring) using hz₂
    exact ((ih (Z ⊓ z₁) (inf_lt_left.2 hz₁')).union (ih (Z ⊓ z₂) (inf_lt_left.2 hz₂'))).mono
      fun P hP ↦ (h hP).imp (⟨hP, ·⟩) (⟨hP, ·⟩)

/-- The restriction of a constructible Weil sheaf to a small étale site is noetherian. -/
theorem isNoetherianObject_toSmall {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (p : LisseEtale S F) (m : ℕ)
    {ℓ : ℕ} {V : Charts.WeilSheaf S F R} (hV : Charts.IsConstructible ℓ V) :
    isNoetherianObject ((toSmall p m R).obj V) := by
  let := p.structureMap.toRingHom.toAlgebra
  have : Algebra.FiniteType F p.ring := p.finiteType
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F p.ring
  have (U : p.spectrum.AffineEtale) : IsNoetherianRing (ring U) :=
    Algebra.FiniteType.isNoetherianRing p.ring (ring U)
  obtain ⟨ι, _, q, t, h⟩ := hasSections_univ ((hV m).1 p)
  let G := (siteRestriction (Scheme.AffineEtale.topology p.spectrum) (etaleTopology S F)
    (smallCharts p m) R).obj V
  refine (EtaleDuality.AffineEtale.isNoetherianObject_of_sections (G := G) (V := q) t
    fun U s w ↦ ?_).prop
  obtain ⟨Y, f, hw, i, g, h⟩ := h U s w trivial
  exact ⟨Y, f, hw, .inr ⟨i, g, h⟩⟩

end WeightDuality
