import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.GeneratorMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.UniqueDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Absorb.Kinds
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Renumbered
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.RimMotion
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ComponentParity

/-!
# Held pairs of the kinds of two windows

Pairs of maps of the kinds of two windows between diagrams cut alike round the disc compose. At a
drawing common to the two surfaces the second map can be followed by a renumbering, so the two act
on one replacement, and where the pieces over the disc have a generator of the degree the two
induce one map up to a factor.

## Main definitions

* `LinkHomology.KhovanovRozansky.IsKindHeld`: the relation by which values in windows are held.

## Main results

* `IsKindPair.comp_discCut`, `IsKindHeld.comp`;
* `IsKindHeld.upToFactor_eq_of_isotopy`, `IsKindHeld.upToFactor_eq_of_morse`.
-/

noncomputable section

open Set

namespace Canon

/-- Over a column with at most one critical point the number of components changes by the degree
of what is passed, modulo two. -/
theorem LinkCobordism.IsColumn.natCast_numComponents {L₀ L₁ L L' : Link}
    {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r s t : ℝ} {d e : ℤ} (h : T.IsColumn c r s t)
    (hT : T.IsFine) (he : T.HasLocalDegree d c r s t e)
    (hone : ∀ p ∈ T.columnPiece c r s t, ∀ q ∈ T.columnPiece c r s t, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hd : ∀ p ∈ T.columnPiece c r s t, T.IsCriticalPoint p → (d : ZMod 2) = 1)
    (hL : T.IsSliceAt s L) (hL' : T.IsSliceAt t L') :
    (L'.numComponents : ZMod 2) = L.numComponents + (e : ZMod 2) := by
  rcases he with ⟨hreg, rfl⟩ | ⟨⟨p, hp, hpc⟩, rfl⟩
  · rw [numComponents_eq_of_regular h.lt.le h.subset
      (fun q _ hqt hc => hreg q (h.mem_columnPiece hc hqt) hc) hL hL', Int.cast_zero, add_zero]
  · rw [hd p hp hpc]
    refine hT.natCast_numComponents_of_critical h.subset hpc ⟨?_, ?_⟩
      (fun q hq hqt => hone q (h.mem_columnPiece hq hqt) p hp hq hpc) hL hL'
    · exact hp.2.2.1.lt_of_ne fun e => (h.generic_start.1 p ⟨hp.1, e.symm, mem_univ _⟩).1 hpc
    · exact hp.2.2.2.lt_of_ne fun e => (h.generic_end.1 p ⟨hp.1, e, mem_univ _⟩).1 hpc

namespace LinkHomology.KhovanovRozansky

open LinkCobordism

/-- A generator moves along equalities of codes with their numbers of ends. -/
theorem HasGenerator.of_sigma_eq {n b m : ℕ} {d : ℤ} {T T' : VirtualTangleDiagram b}
    {F F' : VirtualTangleDiagram m} (h : HasGenerator n F F' d)
    (e : (⟨b, T⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, F⟩)
    (e' : (⟨b, T'⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, F'⟩) : HasGenerator n T T' d := by
  obtain ⟨rfl, eT⟩ := Sigma.mk.inj_iff.1 e
  obtain ⟨-, eT'⟩ := Sigma.mk.inj_iff.1 e'
  obtain rfl := eq_of_heq eT
  obtain rfl := eq_of_heq eT'
  exact h

variable {L₀ L₁ : Link} {T G G' : LinkCobordism L₀ L₁} {n : ℕ} {d d' : ℤ} {c : ℝ × ℝ}
  {r a b u v w : ℝ}

section Compose

variable {N N' : ℕ} {k : Fin (1 + N) → ℕ} {k' : Fin (1 + N') → ℕ} {A : ArcCode k 0}
  {A' : ArcCode k' 0} {D D' D'' E E' E'' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
  {C'' : DiscCut A D''} {C₀ : DiscCut A' E} {C₁ : DiscCut A' E'} {C₂ : DiscCut A' E''}
  {h : C.SharesPieces C'} {h' : C'.SharesPieces C''} {k₀ : C₀.SharesPieces C₁}
  {k₁ : C₁.SharesPieces C₂}

/-- Composed replacements of cuts alike round a disc give maps of one kind. -/
theorem IsKindMap.of_trans_discCut
    {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
    (hf : IsKindMap T n d c r u v
      ((DiscCut.replacement h).trans (DiscCut.replacement h') rfl) f) :
    IsKindMap T n d c r u v (DiscCut.replacement (h.trans h')) f := by
  let L := DiscCut.replacement h
  let L' := DiscCut.replacement h'
  let M := DiscCut.replacement (h.trans h')
  have hc := DiscCut.crossings_trans_replacement h h'
  have hm := DiscCut.marks_trans_replacement h h'
  have ha := DiscCut.arcs_trans_replacement h h'
  exact ⟨fun hreg => (hf.1 hreg).restrict (L := L.trans L' rfl) (hσ := hc.ge) (hslot := M.slot_eq)
      (harc := M.arc_eq) hm.ge ha.ge, fun hcrit => ⟨(hf.2 hcrit).1.restrict (L := L.trans L' rfl)
        (hσ := hc.ge) (hslot := M.slot_eq) (harc := M.arc_eq) hm.ge ha.ge, fun hnull =>
        (hf.2 hcrit).2 (hnull.restrict (L := M) (hσ := hc.le) (hslot := (L.trans L' rfl).slot_eq)
          (harc := (L.trans L' rfl).arc_eq) hm.le ha.le)⟩⟩

/-- Pairs between diagrams cut alike round a disc compose. -/
theorem IsKindPair.comp_discCut
    {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
    {g : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
    {f' : (DiscCut.replacement k₀).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₀).marking'.Chain}
    {g' : (DiscCut.replacement k₁).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁).marking'.Chain}
    (hf : IsKindPair G G' n d d' c r u v (DiscCut.replacement h) (DiscCut.replacement k₀) f f')
    (hg : IsKindPair G G' n d d' c r v w (DiscCut.replacement h') (DiscCut.replacement k₁) g g')
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hmid : G.IsGenericOver v (roundDisc c r)) (hmid' : G'.IsGenericOver v (roundDisc c r))
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    IsKindPair G G' n d d' c r u w (DiscCut.replacement (h.trans h'))
      (DiscCut.replacement (k₀.trans k₁)) (g ∘ₗ f) (g' ∘ₗ f') := by
  obtain ⟨hk, hk', hd⟩ := hf.comp hg rfl (DiscCut.sharesOutside h h') rfl
    (DiscCut.sharesOutside k₀ k₁) hone hone'
    (fun p hp hpc e => (hmid.1 p ⟨hp.1, e, hp.2.1⟩).1 hpc)
    (fun p hp hpc e => (hmid'.1 p ⟨hp.1, e, hp.2.1⟩).1 hpc) hau huv hvw hwb
  exact ⟨hk.of_trans_discCut, hk'.of_trans_discCut, hd⟩

end Compose

section Held

variable {m : ℕ}

/-- The relation at a time and numbered rim by which values in a pair of windows with one critical
point at most are held since the time `a`: a pair of maps of the kinds of the two, out of a diagram
with the piece `T₀` over the disc, the parity changing as the kind says and the numbering following
the second surface. -/
def IsKindHeld (G G' : LinkCobordism L₀ L₁) (n : ℕ) (d d' : ℤ) (c : ℝ × ℝ) (r a : ℝ)
    (e : Fin m → PictureEnd) (T₀ : VirtualTangleDiagram m) (τ : ℝ) (eτ : Fin m → PictureEnd)
    {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' D'' : LinkDiagram} {C : DiscCut A D}
    {C' : DiscCut A D'} {C'' : DiscCut A D''} (h : C.SharesPieces C') (h' : C.SharesPieces C'')
    (f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain)
    (f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain) :
    Prop :=
  IsKindPair G G' n d d' c r a τ (DiscCut.replacement h) (DiscCut.replacement h') f f' ∧
    G'.IsRimMotion c r a τ e eτ ∧
    (⟨_, C.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩ ∧
    ∃ e', G'.HasLocalDegree d' c r a τ e' ∧ resolutionParity D'' - resolutionParity D =
      (e' : ZMod 2) + C.disc.numCrossings + C''.disc.numCrossings

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D : LinkDiagram} {C : DiscCut A D}
  {e : Fin m → PictureEnd} {T₀ : VirtualTangleDiagram m}

/-- The identity of a cut diagram is held with itself at a time of general position. -/
theorem isKindHeld_id (hgen : G.IsGenericOver a univ) (hgen' : G'.IsGenericOver a univ)
    (hrim : G'.IsRimMotion c r a a e e)
    (hC : (⟨_, C.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩) :
    IsKindHeld G G' n d d' c r a e T₀ a e (DiscCut.SharesPieces.refl C)
      (DiscCut.SharesPieces.refl C) LinearMap.id LinearMap.id := by
  have hreg : ∀ {H : LinkCobordism L₀ L₁}, H.IsGenericOver a univ →
      ∀ p ∈ H.columnPiece c r a a, ¬ H.IsCriticalPoint p := fun hH p hp =>
    (hH.1 p ⟨hp.1, le_antisymm hp.2.2.2 hp.2.2.1, mem_univ _⟩).1
  have hid : ∀ {H : LinkCobordism L₀ L₁} {δ : ℤ}, H.IsGenericOver a univ →
      IsKindMap H n δ c r a a (DiscCut.replacement (DiscCut.SharesPieces.refl C)) LinearMap.id :=
    fun hH => ⟨fun _ => by rw [sub_self]; exact C.isHomotopyEquivalence_id n,
      fun ⟨p, hp, hpc⟩ => absurd hpc (hreg hH p hp)⟩
  refine ⟨⟨hid hgen, hid hgen', 0, 0, 0, .inl ⟨hreg hgen, rfl⟩, .inl ⟨hreg hgen', rfl⟩,
    by simp, by simp⟩, hrim, hC, 0, .inl ⟨hreg hgen', rfl⟩, ?_⟩
  rw [sub_self, Int.cast_zero, zero_add, CharTwo.add_self_eq_zero]

variable {D' D'' : LinkDiagram} {C₁ : DiscCut A D'} {C₁' : DiscCut A D''} {h : C.SharesPieces C₁}
  {h' : C.SharesPieces C₁'} {E E' : LinkDiagram} {C₂ : DiscCut A E} {C₂' : DiscCut A E'}
  {k₁ : C₁.SharesPieces C₂} {k₁' : C₁'.SharesPieces C₂'} {eτ eτ' : Fin m → PictureEnd}
  {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
  {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
  {g : (DiscCut.replacement k₁).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁).marking'.Chain}
  {g' : (DiscCut.replacement k₁').marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁').marking'.Chain}

/-- Held pairs go on by pairs of kind maps with the parity of their kind. -/
theorem IsKindHeld.comp (hf : IsKindHeld G G' n d d' c r a e T₀ u eτ h h' f f')
    (hg : IsKindPair G G' n d d' c r u v (DiscCut.replacement k₁) (DiscCut.replacement k₁') g g')
    (hpar : ∀ e', G'.HasLocalDegree d' c r u v e' → resolutionParity E' - resolutionParity D'' =
      (e' : ZMod 2) + C₁'.disc.numCrossings + C₂'.disc.numCrossings)
    (hrim : G'.IsRimMotion c r u v eτ eτ')
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hmid : G.IsGenericOver u (roundDisc c r)) (hmid' : G'.IsGenericOver u (roundDisc c r))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    IsKindHeld G G' n d d' c r a e T₀ v eτ' (h.trans k₁) (h'.trans k₁') (g ∘ₗ f) (g' ∘ₗ f') := by
  obtain ⟨hpair, hr, hC, e₁, he₁, hp₁⟩ := hf
  obtain ⟨-, -, -, e₂, -, -, he₂, -⟩ := id hg
  refine ⟨hpair.comp_discCut hg hone hone' hmid hmid' le_rfl hau huv hvb,
    hr.trans hrim hau huv, hC, e₁ + e₂, he₁.add he₂ hone'
      (fun p hp hpc e => (hmid'.1 p ⟨hp.1, e, hp.2.1⟩).1 hpc) le_rfl hau huv hvb, ?_⟩
  rw [← sub_add_sub_cancel (resolutionParity E') (resolutionParity D'') (resolutionParity D), hp₁,
    hpar e₂ he₂]
  push_cast
  linear_combination (C₁'.disc.numCrossings : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

end Held

section End

variable {m : ℕ} {P : OuterPicture m} {l : P.Listing} {ρ : ℝ} {V : DrawnDiagram}
  {S S' : P.ListedSection l c r ρ V} {H : LinkDiagram} {C : DiscCut l.code H}
  {h : C.SharesPieces S.discCut} {h' : C.SharesPieces S'.discCut} {e : Fin m → PictureEnd}
  {T₀ : VirtualTangleDiagram m} {q q' : ℤ}
  {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
  {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
  {ψ ψ' : GradedMap n H V.diagram}

/-- The piece over the disc of a cut along a listed picture is the filling. -/
theorem sigma_disc_eq (S : P.ListedSection l c r ρ V) :
    (⟨_, S.discCut.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, S.filling.code⟩ :=
  congrArg (fun j => (⟨_, (S.fits.parts S.filling j).code⟩ : Σ b, VirtualTangleDiagram b))
    (P.discFirst_castAdd 0)

/-- At a common drawing the second map of a held pair can be brought to the replacement of the
first, with the same induced map up to a factor. -/
theorem IsKindHeld.exists_pair (hf : IsKindHeld G G' n d d' c r a e T₀ b P.rim h h' f f')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (hab : a ≤ b) (hgen : G.IsGenericOver b univ)
    (hgen' : G'.IsGenericOver b univ)
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hf' : DiscCut.IsPureMap n q' h' f') (hψ' : (DiscCut.replacement h').Induces n q' f' ψ') :
    ∃ f'', IsKindPair G G' n d d' c r a b (DiscCut.replacement h) (DiscCut.replacement h) f f'' ∧
      DiscCut.IsPureMap n q' h f'' ∧ ∃ χ, (DiscCut.replacement h).Induces n q' f'' χ ∧
        χ.upToFactor = ψ'.upToFactor := by
  obtain ⟨k, hk, hkp, χ, hχ, hid⟩ := S'.exists_isHomotopyEquivalence_renumbered (n := n) S hcr
  have hreg : ∀ {J : LinkCobordism L₀ L₁}, J.IsGenericOver b univ →
      ∀ p ∈ J.columnPiece c r b b, ¬ J.IsCriticalPoint p := fun hJ p hp =>
    (hJ.1 p ⟨hp.1, le_antisymm hp.2.2.2 hp.2.2.1, mem_univ _⟩).1
  have hpair : IsKindPair G G' n d d' c r b b
      (DiscCut.replacement (DiscCut.SharesPieces.refl S.discCut))
      (DiscCut.replacement (S'.sharesPieces_discCut S)) LinearMap.id k :=
    ⟨⟨fun _ => by rw [sub_self]; exact S.discCut.isHomotopyEquivalence_id n,
        fun ⟨p, hp, hpc⟩ => absurd hpc (hreg hgen p hp)⟩,
      ⟨fun _ => by rw [sub_self]; exact hk,
        fun ⟨p, hp, hpc⟩ => absurd hpc (hreg hgen' p hp)⟩,
      0, 0, 0, .inl ⟨hreg hgen, rfl⟩, .inl ⟨hreg hgen', rfl⟩, by simp, by simp⟩
  have t := hf.1.comp_discCut hpair hone hone' (hgen.mono (subset_univ _))
    (hgen'.mono (subset_univ _)) le_rfl hab le_rfl le_rfl
  have hp := hkp.comp hf'
  have hi := hkp.induces_comp hf' hψ' hχ
  rw [add_zero] at hp hi
  refine ⟨k ∘ₗ f', t, hp, _, hi, ?_⟩
  rw [GradedMap.upToFactor_comp, hid, GradedMap.upToFactor_id]
  exact CategoryTheory.Category.comp_id _

variable {χ₀ : ℤ}

/-- **At the last time of a pair of isotopy windows held maps induce one class**, where the first
piece has a generator to itself. -/
theorem IsKindHeld.upToFactor_eq_of_isotopy
    (hf : IsKindHeld G G' n d d' c r a e T₀ b P.rim h h' f f')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (hp : IsWindowPair G G' c r a b)
    (hχ₀ : HasEulerChar (G.below a) χ₀) (hw : G.IsIsotopyWindow c r a b)
    (hw' : G'.IsIsotopyWindow c r a b) (hG : HasGenerator n T₀ T₀ 0)
    (hfp : DiscCut.IsPureMap n q h f) (hψ : (DiscCut.replacement h).Induces n q f ψ)
    (hf' : DiscCut.IsPureMap n q' h' f') (hψ' : (DiscCut.replacement h').Induces n q' f' ψ') :
    ψ.upToFactor = ψ'.upToFactor := by
  obtain ⟨f'', hpair, hp'', χ, hχ, hχψ⟩ := hf.exists_pair hcr hw.lt.le hp.generic_end.1
    hp.generic_end.2 (fun p hp _ _ hpc => absurd hpc (hw.regular p hp))
    (fun p hp _ _ hpc => absurd hpc (hw'.regular p hp)) hf' hψ'
  have hgen := hG.of_sigma_eq hf.2.2.1 hf.2.2.1
  have I := DiscCut.innerTangle h
  have hzero : ∀ {g : (DiscCut.replacement h).marking.Chain →ₗ[ℚ]
      (DiscCut.replacement h).marking'.Chain} {p : ZMod 2} {q : ℤ},
      (DiscCut.replacement h).IsHomotopyEquivalence n p g →
      (DiscCut.replacement h).IsChainMap n p q g → q = 0 := fun he hc =>
    (he.1.degree_eq hc (I.not_isNullHomotopic_of_isHomotopyEquivalence hgen he)).symm
  obtain rfl := hzero (hpair.1.1 hw.regular) hfp.1
  obtain rfl := hzero (hpair.2.1.1 hw'.regular) hp''.1
  exact (hpair.upToFactor_eq_of_isotopy hp hχ₀ I hw hw' hgen hψ hχ).trans hχψ

/-- **At the last time of a pair of Morse windows held maps induce one class**, where the first
piece and the fillings at the last time have a generator of the degree of the critical point. -/
theorem IsKindHeld.upToFactor_eq_of_morse
    (hf : IsKindHeld G G' n d d' c r a e T₀ b P.rim h h' f f')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (hp : IsWindowPair G G' c r a b)
    (hχ₀ : HasEulerChar (G.below a) χ₀) (hw : G.IsMorseWindow c r a b)
    (hw' : G'.IsMorseWindow c r a b)
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hG : ∀ F : V.link.HoleFilling (.disc c r) P.rim, HasGenerator n T₀ F.code d')
    (hfp : DiscCut.IsPureMap n q h f) (hψ : (DiscCut.replacement h).Induces n q f ψ)
    (hf' : DiscCut.IsPureMap n q' h' f') (hψ' : (DiscCut.replacement h').Induces n q' f' ψ') :
    ψ.upToFactor = ψ'.upToFactor := by
  obtain ⟨f'', hpair, hp'', χ, hχ, hχψ⟩ := hf.exists_pair hcr hw.lt.le hp.generic_end.1
    hp.generic_end.2 hone hone' hf' hψ'
  obtain ⟨p, hp₀, hnd, -⟩ := hw.exists_critical
  obtain ⟨p', hp₀', hnd', -⟩ := hw'.exists_critical
  obtain ⟨hc, hnull⟩ := hpair.1.2 ⟨p, hp₀, hnd.1⟩
  obtain ⟨hc', hnull'⟩ := hpair.2.1.2 ⟨p', hp₀', hnd'.1⟩
  obtain rfl := hc.degree_eq hfp.1 hnull
  obtain rfl := hc'.degree_eq hp''.1 hnull'
  obtain ⟨-, -, hC, e', he', hpar⟩ := hf
  obtain rfl : e' = d' := by
    rcases he' with ⟨hno, -⟩ | ⟨-, he'⟩
    exacts [absurd hnd'.1 (hno p' hp₀'), he']
  refine (hpair.upToFactor_eq_of_morse hp hχ₀ (DiscCut.innerTangle h) hw hw'
    ((hG S.filling).of_sigma_eq hC (sigma_disc_eq S)) ?_ hψ hχ).trans hχψ
  have hS := resolutionParity_sub_of_cuts S.discCut.cut S'.discCut.cut
    (S.sharesPieces_discCut S').1
  rw [sub_self, Nat.cast_add, CharTwo.add_self_eq_zero, zero_add] at hS
  rw [hpar, CharTwo.add_eq_zero.1 hS.symm]

end End

end LinkHomology.KhovanovRozansky

end Canon

end
