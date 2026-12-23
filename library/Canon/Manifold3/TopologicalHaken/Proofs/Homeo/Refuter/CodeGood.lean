/-
In a choice of two tested codes every isomorphism is as good as one.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.ChoiceGood
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeChoices
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexTest

/-!
# Choices of tested codes of pieces

The vertices of a tested code decide their reflections, and those centralised by surfaces have
inner places or mirror ends.  So an isomorphism of the groups of two tested codes that keeps the
parity lies in a choice with a solvable system in which every isomorphism is good for a question
on the pieces where it is.

## Main results

* `LowDimensionalTopology.PieceCode.isDecidedMirror_of_tested`,
  `LowDimensionalTopology.PieceCode.innerPlace_or_isMirrorEnd_of_tested`.
* `LowDimensionalTopology.PieceCode.exists_choice_good`.
-/

open Computability Computability.IntegerSystem LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.PieceCode

variable {c c' : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {χ' : listedGroup c'.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {m' : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c'.1.toGraphCode.vertex e.1))}
  {K K' : Type} [Group K] [Group K'] {D D' : Type}
  {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
  {Γ' : GraphGroup K' (Fin c'.1.toGraphCode.numVertices) D'}
  (M : c.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
  (M' : c'.1.toGraphCode.Marking Γ') (hV' : ∀ v, M'.vertexEquiv v = v)
  (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)
  (hwf' : c'.1.isWellFormed = true) (hm' : c'.1.HasMarks m')


/-- At a cusp an odd involution is the reflection and its even centraliser is the end. -/
theorem cusp_reflection (ht : ∀ v, IsTestedVertex c χ m v) {v : Fin c.1.toGraphCode.numVertices}
    (hcusp : c.isCusp v = true) :
    ∃ (ι : TorusEnd →* listedGroup (c.1.toGraphCode.vertex v)) (r : _), m (v, 0) = .inl ι ∧
      Function.Injective ι ∧ (∀ x y : listedGroup (c.1.toGraphCode.vertex v), Commute x y) ∧
      (∀ x, (c.markedVertex χ m v).parity x = 1 ↔ x ∈ ι.range) ∧
      ∀ x, (c.markedVertex χ m v).parity x = Multiplicative.ofAdd 1 → x * x = 1 → x = r := by
  obtain ⟨ι, r, hι, hinj, hcu, hpar⟩ := (ht v).cusp hcusp
  exact ⟨ι, r, hι, hinj, hcu.commute_all, hpar, fun x hx hx2 =>
    hcu.eq_of_sq (fun h => by rw [(hpar x).2 h] at hx; exact absurd hx (by decide)) hx2⟩

/-- **The vertices of a tested code decide their reflections.** -/
theorem isDecidedMirror_of_tested (ht : ∀ v, IsTestedVertex c χ m v)
    (v : Fin c.1.toGraphCode.numVertices) (x : listedGroup (c.1.toGraphCode.vertex v))
    (hx : (c.markedVertex χ m v).parity x = Multiplicative.ofAdd 1) (hx2 : x * x = 1) :
    IsDecidedMirror (markedGraph M hV hwf hm χ) (endsCode c) v x := by
  have hne : (c.markedVertex χ m v).parity x ≠ 1 := by rw [hx]; decide
  by_cases hcusp : c.isCusp v = true
  · obtain ⟨ι, r, -, -, -, -, huniq⟩ := cusp_reflection ht hcusp
    exact Or.inr (Or.inr ⟨hx, hx2, fun y hy hy2 =>
      (huniq y hy hy2).trans (huniq x hx hx2).symm ▸ IsConj.refl _⟩)
  have hv : (v : ℕ) ∉ (endsCode c).2.1 := fun h => hcusp (mem_absorbing_iff.1 h).2
  rcases (ht v).allMirrors (Bool.eq_false_iff.2 hcusp) x hx2 hne with
    ⟨j, hj, hjx⟩ | ⟨e, he, hright, k, hk, hkx⟩
  · exact Or.inl ⟨hv, j, hj, hjx.symm⟩
  · exact Or.inr (Or.inl ⟨hv, e, he, hright, k, hk, hkx.symm⟩)

/-- **A reflection centralised by a surface has an inner place or a mirror end.** -/
theorem innerPlace_or_isMirrorEnd_of_tested (hc : c.isStandard = true)
    (ht : ∀ v, IsTestedVertex c χ m v) {table : MemberTable}
    {lies : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      ℕ → listedGroup (c.1.toGraphCode.vertex v) ≃* listedGroup (c'.1.toGraphCode.vertex w) → Prop}
    (htable : MarkedGraph.IsTable (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
      (endsCode c) (endsCode c') table lies)
    {k : Choice} (hk : k ∈ choices (endsCode c) (endsCode c') table) {I : GraphGroup.Iso Γ Γ'}
    (hI : MarkedGraph.InChoice (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
      (endsCode c) table lies k I) {g : ℕ} (hg : 0 < g)
    (v : Fin c.1.toGraphCode.numVertices) (x : listedGroup (c.1.toGraphCode.vertex v))
    (hx : (c.markedVertex χ m v).parity x = Multiplicative.ofAdd 1) (hx2 : x * x = 1)
    (hsurface : Nonempty (↥(Subgroup.centralizer {x} ⊓ (c.markedVertex χ m v).parity.ker) ≃*
      PresentedGroup {Port.SurfaceWord.orientableWord g})) :
    InnerPlace (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ') (endsCode c) table
        lies k v ∨ IsMirrorEnd (markedGraph M hV hwf hm χ) (endsCode c) v x := by
  have hdec := isDecidedMirror_of_tested M hV hwf hm ht v x hx hx2
  have hX := hasNumbers M hV hwf hm hc fun v => (ht v).standard
  by_cases hcusp : c.isCusp v = true
  · obtain ⟨ι, r, hι, hinj, hcomm, hpar, -⟩ := cusp_reflection ht hcusp
    have habs : (v : ℕ) ∈ (endsCode c).2.1 :=
      mem_absorbing_iff.2
        ⟨by simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using v.2, hcusp⟩
    obtain ⟨d, rfl, -, -⟩ := hX.absorbing_dart v habs
    have hmark : (c.markedVertex χ m (Γ.src d)).mark (graphEnd M d) = .inl ι := by
      have he : graphEnd M d = c.1.endNumber ((Γ.src d : ℕ), 0) :=
        eq_endNumber_of_isSmall hc (isSmall_of_isCusp hcusp)
          ((markedGraph M hV hwf hm χ).num_mem d)
      rw [he, mark_endNumber, hι]
    refine Or.inr ⟨hdec, graphEnd M d, ι, 1, Or.inr ⟨d, rfl, rfl⟩, hmark, hinj, fun z => ?_,
      fun q _ z _ => by rw [(hcomm q z).eq, mul_inv_cancel_right]⟩
    rw [inv_one, one_mul, mul_one]
    exact ⟨fun hz => ⟨hcomm z x, (hpar z).2 hz⟩, fun hz => (hpar z).1 hz.2⟩
  have hv : (v : ℕ) ∉ (endsCode c).2.1 := fun h => hcusp (mem_absorbing_iff.1 h).2
  rcases (ht v).mirrorPlaces (Bool.eq_false_iff.2 hcusp) x hx2 (by rw [hx]; decide) g hg hsurface
    with ⟨h2, j, hj, hjx⟩ | ⟨e, ι, y, he, hmark, hinj, hrange, hself⟩
  · exact Or.inl (innerPlace_of_surface hX htable hk hI hv ⟨j, hj, hjx.symm⟩ h2 hsurface)
  · exact Or.inr ⟨hdec, e, ι, y, Or.inl ⟨hv, he⟩, hmark, hinj, hrange, hself⟩

/-- **An isomorphism that keeps the parity lies in a choice with a solvable system in which every
isomorphism is good where it is.** -/
theorem exists_choice_good (hc : c.isStandard = true) (hc' : c'.isStandard = true)
    (ht : ∀ v, IsTestedVertex c χ m v) (ht' : ∀ v, IsTestedVertex c' χ' m' v)
    {table : MemberTable}
    {lies : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      ℕ → listedGroup (c.1.toGraphCode.vertex v) ≃* listedGroup (c'.1.toGraphCode.vertex w) → Prop}
    (htable : MarkedGraph.IsTable (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
      (endsCode c) (endsCode c') table lies)
    (Φ : listedGroup c.1.toGraphCode.presentation ≃* Γ.Group)
    (hΦ : ∀ v x, Φ (c.1.toGraphCode.incl v x) = Γ.vert (M.vertexEquiv v) (M.grpEquiv v x))
    (Φ' : listedGroup c'.1.toGraphCode.presentation ≃* Γ'.Group)
    (hΦ' : ∀ v x, Φ' (c'.1.toGraphCode.incl v x) = Γ'.vert (M'.vertexEquiv v) (M'.grpEquiv v x))
    (Ψ : listedGroup c.1.toGraphCode.presentation ≃* listedGroup c'.1.toGraphCode.presentation)
    (hΨ : ∀ g, χ' (Ψ g) = χ g) :
    ∃ k ∈ choices (endsCode c) (endsCode c') table,
      IsSolvable (choiceSystem (endsCode c) (endsCode c') table k) ∧
      ∀ (J : GraphGroup.Iso Γ Γ') (F : Γ.Group ≃* Γ'.Group) (y : _ → Γ'.Group),
        MarkedGraph.InChoice (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
          (endsCode c) table lies k J →
        (∀ v a, F (Γ.vert v a) = y v * Γ'.vert _ (J.grpEquiv v a) * (y v)⁻¹) →
        (∀ d, F (Γ.dart d) = y (Γ.src d) * J.dartValue d * (y (Γ.tgt d))⁻¹) →
        ∀ (p : (PieceInput × PieceInput) × Bool) (P Q : List (List ℕ)) (a a' : ℕ),
          IsPiece p.1.1 → IsPiece p.1.2 → treeTest p.1.1.1 a P = true →
          treeTest p.1.2.1 a' Q = true →
          ∀ (E : pieceGroup p.1.1 P ≃* listedGroup c.1.toGraphCode.presentation)
            (E' : pieceGroup p.1.2 Q ≃* listedGroup c'.1.toGraphCode.presentation),
            IsMirrorParity p.1.1 P (χ.comp E.toMonoidHom) →
            IsMirrorParity p.1.2 Q (χ'.comp E'.toMonoidHom) →
            IsGoodMap p P Q (E'.symm.toMonoidHom.comp (Ψ.toMonoidHom.comp E.toMonoidHom)) →
            IsGoodMap p P Q (E'.symm.toMonoidHom.comp
              (((Φ.trans F).trans Φ'.symm).toMonoidHom.comp E.toMonoidHom)) := by
  have hv := fun v => (ht v).standard
  have hk := fun v => (ht v).kindData
  obtain ⟨k, hkmem, hsol, I, x, e, q, hI, -, -, hev, hed, he⟩ := exists_choice_of_mulEquiv M hV M'
    hV' hwf hm hwf' hm' hc hc' hv (fun v => (ht' v).standard) hk (fun v => (ht' v).kindData)
    htable Φ hΦ Φ' hΦ' Ψ hΨ
  refine ⟨k, hkmem, hsol,
    fun J F y hJ hFv hFd p P Q a a' hP hQ htree htree' E E' hπ hπ' hgood => ?_⟩
  have hstd := isStandardGraph M hc hm hv hk Φ hΦ
  let e₀ := e.trans (MulAut.conj (x Γ.root))
  have he₀ : ∀ g, e₀ g = Φ' (Ψ (Φ.symm g)) := fun g => by
    show x Γ.root * e g * (x Γ.root)⁻¹ = _
    rw [he]
    group
  have hπΓ : IsMirrorParity p.1.1 P ((χ.comp Φ.symm.toMonoidHom).comp (E.trans Φ).toMonoidHom) := by
    convert hπ using 1
    exact MonoidHom.ext fun g => by simp
  have hπΓ' : IsMirrorParity p.1.2 Q
      ((χ'.comp Φ'.symm.toMonoidHom).comp (E'.trans Φ').toMonoidHom) := by
    convert hπ' using 1
    exact MonoidHom.ext fun g => by simp
  have hgood₀ : IsGoodMap p P Q ((E'.trans Φ').symm.toMonoidHom.comp
      (e₀.toMonoidHom.comp (E.trans Φ).toMonoidHom)) := by
    convert hgood using 1
    exact MonoidHom.ext fun g => by simp [he₀]
  have key := isGoodMap_of_inChoice (X := markedGraph M hV hwf hm χ)
    (X' := markedGraph M' hV' hwf' hm' χ') (hasNumbers M hV hwf hm hc hv) htable hkmem hI hJ
    (e := e₀) (e' := F) (x := fun v => x Γ.root * q v) (x' := y)
    (fun v a => by
      show x Γ.root * e (Γ.vert v a) * (x Γ.root)⁻¹ = _
      rw [hev]; group)
    (fun d => by
      show x Γ.root * e (Γ.dart d) * (x Γ.root)⁻¹ = _
      rw [hed]; group)
    hFv hFd (χ := χ.comp Φ.symm.toMonoidHom) hstd.isRigidGraph
    (fun v z => (hstd.parity_eq v _).trans (parity_vertexGroupEquiv M hV Φ hΦ hstd v z))
    (fun d => (hv (Γ.src d)).evenEnd (graphEnd M d) (List.mem_filter.2
      ⟨(markedGraph M hV hwf hm χ).num_mem d, decide_eq_true
        (by obtain ⟨s, rfl⟩ := M.dartEquiv.surjective d
            simpa [graphEnd] using endNumber_mem_gluedEnds (c := c) s)⟩))
    (fun v hv' => (hV v) ▸ (mem_graphSmall M v).2 (isSmall_of_isCusp (mem_absorbing_iff.1 hv').2))
    (isDecidedMirror_of_tested M hV hwf hm ht)
    (fun g hg => innerPlace_or_isMirrorEnd_of_tested M hV M' hV' hwf hm hwf' hm' hc ht htable hkmem
      hI hg)
    hP hQ htree htree' (E.trans Φ) (E'.trans Φ') (χ' := χ'.comp Φ'.symm.toMonoidHom) hπΓ hπΓ'
    hgood₀
  convert key using 1
  exact MonoidHom.ext fun g => by simp

end LowDimensionalTopology.PieceCode
