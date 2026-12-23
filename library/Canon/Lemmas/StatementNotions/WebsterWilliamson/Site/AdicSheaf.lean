import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InverseImageSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf

/-!
# Constructible `ℓ`-adic sheaves and isomorphisms

A section of a sheaf that vanishes near all points is zero, and a projective system of sheaves that
is isomorphic to a constructible `ℓ`-adic sheaf is one.
-/

open CategoryTheory Limits Opposite

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

open StatementNotions.WebsterWilliamson in
/-- A section that vanishes near all points is zero. -/
theorem eq_zero_of_vanishesAt {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    {p : LisseEtale S F} {s : K.obj.obj (op p)} (h : ∀ P, VanishesAt K s P) : s = 0 := by
  let T : Sieve p :=
    { arrows := fun q f ↦ K.obj.map f.op s = 0
      downward_closed := fun {q q' f} (hf : _ = _) g ↦
        congr($(K.obj.map_comp f.op g.op) s).trans
          ((congrArg (K.obj.map g.op) hf).trans (map_zero _)) }
  refine section_ext K (T := T) (fun P ↦ ?_) fun q f hf ↦ hf.trans (map_zero _).symm
  obtain ⟨q, f, hf, hP, h⟩ := h P
  exact ⟨q, f, h, hf, hP⟩

section

variable {K K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {p q : LisseEtale S F}

theorem VanishesAt.app (φ : K ⟶ K') {s : K.obj.obj (op p)} {P : PrimeSpectrum p.ring}
    (h : VanishesAt K s P) : VanishesAt K' (φ.hom.app _ s) P := by
  obtain ⟨q, f, hf, hP, h⟩ := h
  exact ⟨q, f, hf, hP, (congr($(φ.hom.naturality f.op) s)).symm.trans
    ((congrArg (φ.hom.app _) h).trans (map_zero _))⟩

variable (e : K ≅ K')

theorem inv_hom_app {X : (LisseEtale S F)ᵒᵖ} (s : K'.obj.obj X) :
    e.hom.hom.app X (e.inv.hom.app X s) = s :=
  congr(($(e.inv_hom_id)).hom.app X s)

theorem hom_inv_app {X : (LisseEtale S F)ᵒᵖ} (s : K.obj.obj X) :
    e.inv.hom.app X (e.hom.hom.app X s) = s :=
  congr(($(e.hom_inv_id)).hom.app X s)

include e

theorem IsLocallyConstantOn.of_iso {Z : Set (PrimeSpectrum p.ring)} (h : IsLocallyConstantOn K Z) :
    IsLocallyConstantOn K' Z := fun P hP ↦ by
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P hP
  refine ⟨q, f, hf, hP, V.map (e.hom.hom.app (op q)).hom,
    inferInstanceAs (Finite ((e.hom.hom.app (op q)).hom '' V)), fun r g hg t T hT ↦ ?_⟩
  have key (v : K.obj.obj (op q)) : e.hom.hom.app _ (e.inv.hom.app _ t - K.obj.map g.op v) =
      t - K'.obj.map g.op (e.hom.hom.app _ v) := by
    rw [map_sub, inv_hom_app]
    exact congrArg (t - ·) congr($(e.hom.hom.naturality g.op) v)
  have key' (v : K.obj.obj (op q)) : e.inv.hom.app _ (t - K'.obj.map g.op (e.hom.hom.app _ v)) =
      e.inv.hom.app _ t - K.obj.map g.op v := by
    rw [← key, hom_inv_app]
  obtain ⟨v, hv, hv'⟩ := h r g hg (e.inv.hom.app _ t) T hT
  refine ⟨⟨_, v, v.2, rfl⟩, (congrArg (VanishesAt K' · T) (key v)).mp (hv.app e.hom), ?_⟩
  rintro ⟨_, u, hu, rfl⟩ hu'
  exact Subtype.ext (congrArg (e.hom.hom.app _) congr(($(hv' ⟨u, hu⟩
    ((congrArg (VanishesAt K · T) (key' u)).mp (hu'.app e.inv)))).1))

theorem IsInverseImage.of_iso {f : p ⟶ q} (h : IsInverseImage K f) : IsInverseImage K' f :=
  fun _ _ c d f hc hd w T ↦ by
  replace h := h c d f hc hd w
  refine ⟨fun t ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨p', q', a, b, g, s, ha, hb, hT, w, h⟩ := (h T).1 (e.inv.hom.app _ t)
    refine ⟨p', q', a, b, g, e.hom.hom.app _ s, ha, hb, hT, w, ?_⟩
    have h₁ := congr($(e.hom.hom.naturality a.op) (e.inv.hom.app _ t))
    have h₂ := congr($(e.hom.hom.naturality g.op) s)
    refine (congrArg (K'.obj.map a.op) (inv_hom_app e t)).symm.trans (h₁.symm.trans ?_)
    exact (congrArg (e.hom.hom.app _) h).trans h₂
  · have h₁ := congr($(e.inv.hom.naturality f.op) s)
    have h₂ : VanishesAt K (K.obj.map f.op (e.inv.hom.app _ s)) T := h₁ ▸ hs.app e.inv
    exact inv_hom_app e s ▸ ((h T).2 _ h₂).app e.hom

end

instance (ℓ : ℕ) : (IsConstructible ℓ : ObjectProperty
    (ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))).IsClosedUnderIsomorphisms where
  of_iso {K K'} e hK m := by
    have ⟨h₁, h₂, h₃, ⟨h₄⟩⟩ := hK m
    refine ⟨fun p Z hZ hZ' ↦ ?_, fun f ↦ (h₂ f).of_iso (e.app _), ?_⟩
    · obtain ⟨U, hU, hU', h⟩ := h₁ p Z hZ hZ'
      exact ⟨U, hU, hU', h.of_iso (e.app _)⟩
    · have h₀ := e.hom.naturality (homOfLE m.le_succ).op
      have h₅ : (ℓ ^ m • 𝟙 (K'.obj (op (m + 1)))) ≫ K'.map (homOfLE m.le_succ).op = 0 := by
        rw [← cancel_epi (e.hom.app (op (m + 1))), comp_zero, Preadditive.nsmul_comp,
          Preadditive.comp_nsmul, Category.id_comp, ← h₀, ← Preadditive.nsmul_comp]
        rw [Preadditive.nsmul_comp, Category.id_comp] at h₃
        rw [Preadditive.nsmul_comp, ← Preadditive.nsmul_comp, h₃, zero_comp]
      let π := K.map (homOfLE m.le_succ).op
      have : Epi π := epi_of_isColimit_cofork h₄
      have : Epi (K'.map (homOfLE m.le_succ).op) := by
        rw [← epi_comp_iff_of_epi (e.hom.app (op (m + 1))), ← h₀]
        exact epi_comp π (e.hom.app (op m))
      let i : ShortComplex.mk _ _ h₃ ≅ ShortComplex.mk _ _ h₅ :=
        ShortComplex.isoMk (e.app _) (e.app _) (e.app _) (by simp) h₀.symm
      exact ⟨h₅, ⟨(ShortComplex.exact_of_iso i
        (ShortComplex.exact_of_g_is_cokernel _ h₄)).gIsCokernel⟩⟩

end WebsterWilliamson.Weil
