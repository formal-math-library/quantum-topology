import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MemberStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Links

/-!
# Sheaves with support in an open substack

The stalks of the extension by zero of a sheaf from an open substack are the stalks of the sheaf at
the points of the open substack, and zero at the other points. So extensions by zero of
constructible sheaves are constructible, and those of adic systems are adic.

## Main results

* `Supplements.WebsterWilliamson.exact_of_sheafFiber`: the exactness of a sequence can be seen at
  the stalks.
* `Supplements.WebsterWilliamson.constructibleSheaf_of_openPart`: constructible sheaves.
* `Supplements.WebsterWilliamson.isAdicSystem_of_openPart`: adic systems.
-/

open CategoryTheory Limits Opposite WebsterWilliamson QuotientStack LisseEtale Weil GeometricPoint

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {R : Type} [CommRing R]

/-- A sheaf whose stalks vanish is zero. -/
theorem isZero_of_sheafFiber {K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (h : ∀ P : GeometricPoint S F, IsZero (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R)) :
    IsZero K := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have hs {p : LisseEtale S F} (s : K.obj.obj (op p)) : s = 0 := eq_zero_of_vanishesAt fun T ↦ by
    obtain ⟨P, g, hg, -, hT⟩ := exists_point isOpen_univ (Set.mem_univ T)
    have := ModuleCat.subsingleton_of_isZero (h P)
    exact (isOpen_setOf_vanishesAt s).stableUnderGeneralization
      ((PrimeSpectrum.le_iff_specializes _ _).1 hT) (vanishesAt_of_map hg
        ((germ_eq_zero_iff K (𝟙 P) _).1 (Subsingleton.elim _ _)))
  exact (IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext hs))))

/-- A sequence of sheaves is exact, if the sequences of the stalks are. -/
theorem exact_of_sheafFiber {T : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))}
    (h : ∀ P : GeometricPoint S F, (T.map P.toPoint.sheafFiber).Exact) : T.Exact :=
  T.exact_iff_isZero_homology.2 (isZero_of_sheafFiber fun P ↦
    ((T.map P.toPoint.sheafFiber).exact_iff_isZero_homology.1 (h P)).of_iso
      (T.mapHomologyIso P.toPoint.sheafFiber).symm)

/-- Two geometric points with a map between them lie in the same open substacks. -/
theorem point_mem_iff_of_hom {P Q : GeometricPoint S F} (π : P.toPoint ⟶ Q.toPoint)
    {U : OpenPart S} : P.point ∈ U.1 F ↔ Q.point ∈ U.1 F := by
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm (Over.mk (𝟙 Q)) (𝟙 _)))
  have h := value_comp_eq_of_hom π hg.symm
  exact (point_mem_iff V.hom).symm.trans ((mapPoint_mem_iff g).symm.trans
    (congrArg (QuotientStack.mapPoint · Q.scheme.point ∈ U.1 F) h).to_iff)

section

variable {U : OpenPart S} {K K' : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {φ : K ⟶ K'}
  (h : ∀ P : GeometricPoint S F, P.point ∈ U.1 F → IsIso (P.toPoint.sheafFiber.map φ))
  (h' : ∀ P : GeometricPoint S F, P.point ∉ U.1 F →
    IsZero (P.toPoint.sheafFiber.obj K : ModuleCat.{0} R))

include h h'

/-- Extension by zero keeps the compatibility with inverse images. -/
theorem isCartesian_of_openPart (hK' : IsCartesian S F R K') : IsCartesian S F R K :=
  isCartesian_of_isIso fun {P Q} π ↦ by
    by_cases hP : P.point ∈ U.1 F
    · have := h P hP
      have := h Q ((point_mem_iff_of_hom π).1 hP)
      have := hK'.isIso π
      have w := π.sheafFiber.naturality φ
      have : IsIso (π.sheafFiber.app K ≫ P.toPoint.sheafFiber.map φ) := w ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (P.toPoint.sheafFiber.map φ)
    · exact ⟨0, (h' Q (hP ∘ (point_mem_iff_of_hom π).2)).eq_of_src _ _, (h' P hP).eq_of_src _ _⟩

omit h' in
/-- Over the points of an open substack, a sheaf is constant, if it is isomorphic to a constant
one. -/
theorem isConstantOver_of_openPart [IsNoetherianRing R] {p : LisseEtale S F}
    {D : Set (PrimeSpectrum p.ring)} (hD : ∀ (P : GeometricPoint S F) (f : P.scheme ⟶ p),
      spectrumMap f P.prime ∈ D → P.point ∈ U.1 F)
    (hK' : IsConstantOver D K') : IsConstantOver D K := by
  have h₁ : IsConstantOver D (kernel φ) := isConstantOver_of_isZero fun P f hf ↦ by
    have := h P (hD P f hf)
    exact (isZero_kernel_of_mono (P.toPoint.sheafFiber.map φ)).of_iso
      (PreservesKernel.iso P.toPoint.sheafFiber φ)
  have h₂ : IsConstantOver D (cokernel φ) := isConstantOver_of_isZero fun P f hf ↦ by
    have := h P (hD P f hf)
    exact (isZero_cokernel_of_epi (P.toPoint.sheafFiber.map φ)).of_iso
      (PreservesCokernel.iso P.toPoint.sheafFiber φ)
  exact IsClosedUnderExact.prop_of_exact (P := IsConstantOver D) (f₁ := (0 : kernel φ ⟶ kernel φ))
    (w₁ := zero_comp) (w₂ := kernel.condition φ) (w₃ := cokernel.condition φ)
    ((ShortComplex.exact_iff_mono _ rfl).2 (inferInstanceAs (Mono (kernel.ι φ))))
    (ShortComplex.exact_kernel φ) (ShortComplex.exact_cokernel φ) h₁ h₁ hK' h₂

/-- Let `φ` be a map to a constructible sheaf from a sheaf whose stalks outside an open substack
vanish. If it gives isomorphisms of the stalks in the open substack, then the first sheaf is
constructible. -/
theorem constructibleSheaf_of_openPart [IsNoetherianRing R] (hK' : constructibleSheaf S F R K') :
    constructibleSheaf S F R K := by
  refine ⟨isCartesian_of_openPart h h' hK'.1, fun p Z hZ hZ' ↦ ?_⟩
  obtain ⟨I, hI⟩ := U.2 _ p.point
  have key (P : GeometricPoint S F) (f : P.scheme ⟶ p) :
      spectrumMap f P.prime ∈ (PrimeSpectrum.zeroLocus (I : Set p.ring))ᶜ ↔ P.point ∈ U.1 F := by
    let g := P.value.comp f.algHom
    have h₁ : ¬ I ≤ RingHom.ker g ↔ I.map g = ⊤ := by
      rw [← Ideal.map_eq_bot_iff_le_ker]
      exact ⟨(Ideal.eq_bot_or_top _).resolve_left, fun h h' ↦ bot_ne_top (h'.symm.trans h)⟩
    exact h₁.trans ((hI F g).symm.trans (mapPoint_mem_iff f))
  obtain ⟨W, hW, hZW, hW'⟩ := hK'.2 p Z hZ hZ'
  have ho : IsOpen (PrimeSpectrum.zeroLocus (I : Set p.ring))ᶜ :=
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  by_cases hU : (Z ∩ (PrimeSpectrum.zeroLocus (I : Set p.ring))ᶜ).Nonempty
  · exact ⟨W ∩ _, hW.inter ho, hZ'.2 _ _ hW ho hZW hU, isConstantOver_of_openPart h
      (fun P f hf ↦ (key P f).1 hf.2.2) (hW'.mono fun _ h ↦ ⟨h.1, h.2.1⟩)⟩
  · exact ⟨Set.univ, isOpen_univ, by simpa using hZ'.1, isConstantOver_of_isZero fun P f hf ↦
      h' P fun hP ↦ hU ⟨_, hf.1, (key P f).2 hP⟩⟩

end

/-- Let `φ` be a map to an exact sequence from a sequence whose stalks outside an open substack
vanish. If it gives isomorphisms of the stalks in the open substack, then the first sequence is
exact. -/
theorem exact_of_openPart {U : OpenPart S}
    {T T' : ShortComplex (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))} (φ : T ⟶ T')
    (h : ∀ P : GeometricPoint S F, P.point ∈ U.1 F →
      IsIso (P.toPoint.sheafFiber.mapShortComplex.map φ))
    (h' : ∀ P : GeometricPoint S F, P.point ∉ U.1 F →
      IsZero (P.toPoint.sheafFiber.obj T.X₂ : ModuleCat.{0} R)) (hT' : T'.Exact) : T.Exact :=
  exact_of_sheafFiber fun P ↦ by
    by_cases hP : P.point ∈ U.1 F
    · have := h P hP
      exact (ShortComplex.exact_iff_of_iso (asIso (P.toPoint.sheafFiber.mapShortComplex.map φ))).2
        (hT'.map P.toPoint.sheafFiber)
    · exact ShortComplex.exact_of_isZero_X₂ _ (h' P hP)

/-- Let `φ` be a map to an adic system of sheaves from a system whose stalks outside an open
substack vanish. If it gives isomorphisms of the stalks in the open substack, then the first system
is adic. -/
theorem isAdicSystem_of_openPart {U : OpenPart S} {ℓ : ℕ}
    {H H' : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} {φ : H ⟶ H'}
    [∀ m, Mono (φ.app m)] (h : ∀ (P : GeometricPoint S F) (m : ℕᵒᵖ), P.point ∈ U.1 F →
      IsIso (P.toPoint.sheafFiber.map (φ.app m)))
    (h' : ∀ (P : GeometricPoint S F) (m : ℕᵒᵖ), P.point ∉ U.1 F →
      IsZero (P.toPoint.sheafFiber.obj (H.obj m) : ModuleCat.{0} R)) (hH' : IsAdicSystem ℓ H') :
    IsAdicSystem ℓ H := fun m ↦ by
  obtain ⟨w', ⟨i⟩⟩ := hH' m
  let t := H.map (homOfLE m.le_succ).op
  let t' := H'.map (homOfLE m.le_succ).op
  have hφ : φ.app (op (m + 1)) ≫ t' = t ≫ φ.app (op m) := (φ.naturality _).symm
  have hs : φ.app (op (m + 1)) ≫ (ℓ ^ m • 𝟙 (H'.obj (op (m + 1)))) =
      (ℓ ^ m • 𝟙 _) ≫ φ.app (op (m + 1)) := by simp
  have w : (ℓ ^ m • 𝟙 (H.obj (op (m + 1)))) ≫ t = 0 := by
    rw [← cancel_mono (φ.app (op m)), Category.assoc, ← hφ, ← Category.assoc, ← hs, Category.assoc,
      w', comp_zero, zero_comp]
  let a : ShortComplex.mk _ _ w ⟶ ShortComplex.mk _ _ w' :=
    { τ₁ := φ.app _, τ₂ := φ.app _, τ₃ := φ.app _, comm₁₂ := hs, comm₂₃ := hφ }
  have ht' : Epi t' := epi_of_isColimit_cofork i
  let b : ShortComplex.mk t (0 : H.obj (op m) ⟶ H.obj (op m)) comp_zero ⟶
      ShortComplex.mk t' (0 : H'.obj (op m) ⟶ H'.obj (op m)) comp_zero :=
    { τ₁ := φ.app _, τ₂ := φ.app _, τ₃ := φ.app _, comm₁₂ := hφ
      comm₂₃ := comp_zero.trans zero_comp.symm }
  have h₁ : (ShortComplex.mk _ _ w).Exact := exact_of_openPart a (fun P hP ↦
    @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (h P _ hP) (h P _ hP) (h P _ hP))
      (fun P hP ↦ h' P _ hP) (ShortComplex.exact_of_g_is_cokernel _ i)
  have : Epi t := (ShortComplex.exact_iff_epi _ rfl).1 (exact_of_openPart b (fun P hP ↦
    @ShortComplex.isIso_of_isIso _ _ _ _ _ _ (h P _ hP) (h P _ hP) (h P _ hP))
      (fun P hP ↦ h' P _ hP) ((ShortComplex.exact_iff_epi _ rfl).2 ht'))
  exact ⟨w, ⟨h₁.gIsCokernel⟩⟩

end Supplements.WebsterWilliamson
