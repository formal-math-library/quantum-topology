import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InducesAlike
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.KindHeld

/-!
# Maps over a disc carried to other diagrams

A map over a disc is carried to one between other diagrams when the pieces over the disc are the
same and what makes it of a kind is kept: being pure, null, an equivalence and of a flat kind.

## Main definitions

* `DiscCut.CarriesMap`.

## Main results

* `DiscCut.carriesMap_of_component`: a map acting on the pieces as the first does is carried;
* `DiscCut.exists_carriesMap`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Marking

namespace InnerTangle

variable {D D' E E' : LinkDiagram} {b b' : ℕ} {T T' : VirtualTangleDiagram b}
  {U U' : VirtualTangleDiagram b'} {L : DiagramMatching D D'} {M : DiagramMatching E E'}
  {n : ℕ} {p : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- Pure maps that act on the same tangles alike are null, equivalences and flat together. -/
theorem kinds_of_component (I : InnerTangle L (minimal T) (minimal T'))
    (J : InnerTangle M (minimal U) (minimal U'))
    (eT : (⟨b', U⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T⟩)
    (eT' : (⟨b', U'⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T'⟩) {q : ℤ}
    (hf : L.IsChainMap n p q f) (hg : M.IsChainMap n p q g)
    (hgp : J.source.IsPure J.target g)
    (hc : HEq (J.component hg.1 0) (I.component hf.1 0))
    {q' : ℤ} (hf' : L.IsChainMap n p q' f) (hfp : I.source.IsPure I.target f) :
    M.IsChainMap n p q' g ∧ (M.IsNullHomotopic n p q' g ↔ L.IsNullHomotopic n p q' f) ∧
      (q' = 0 → L.IsHomotopyEquivalence n p f → M.IsHomotopyEquivalence n p g) ∧
      ∀ (hn : 1 ≤ n) (side : Bool) (hg' : M.IsChainMap n p q' g),
        TotalClasses.IsFlatClass hn side q' (I.totalClass hf') →
          TotalClasses.IsFlatClass hn side q' (J.totalClass hg') := by
  obtain ⟨rfl, eT⟩ := Sigma.mk.inj_iff.1 eT
  obtain rfl := eq_of_heq eT
  obtain ⟨-, eT'⟩ := Sigma.mk.inj_iff.1 eT'
  obtain rfl := eq_of_heq eT'
  replace hc := eq_of_heq hc
  obtain ⟨g₀, φ, -, hg₀, -, hfφ, hgφ, hnull, heq⟩ := I.exists_isPure_same J hf' hfp
  obtain rfl : g₀ = g := J.ext_of_extend hg₀.1 hg.1 fun w => by
    rw [hgφ, IsPure.apply_extend J hg.1 hgp, hc, component_apply, hfφ,
      I.target.coefficient_zero_extend]
  refine ⟨hg₀, hnull, heq, fun hn side hg' hflat => ?_⟩
  have e : I.totalClass hf' = J.totalClass hg' := TotalClasses.ofMap_congr _ _ hc.symm
  rw [← e]
  exact hflat

variable {K : DiagramMatching D D'} {q : ℤ}

/-- A pure map of a replacement gives one of a replacement that induces alike, with the same
component and the same maps in homology. -/
theorem InducesAlike.exists_isPure_component {ν : Marking T} {ν' : Marking T'}
    {I : InnerTangle L ν ν'} {J : InnerTangle K ν ν'} (hIJ : I.InducesAlike J)
    (hf : L.IsChainMap n p q f) (hfp : I.source.IsPure I.target f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ (g : K.marking.Chain →ₗ[ℚ] K.marking'.Chain) (hg : K.IsChainMap n p q g),
      J.source.IsPure J.target g ∧ J.component hg.1 0 = I.component hf.1 0 ∧
      ∀ ψ : GradedMap n D D', K.Induces n q g ψ ↔ L.Induces n q f ψ := by
  obtain ⟨g, φ, hg, hgp, hfφ, hgφ, -, -, hind⟩ := hIJ.exists_isPure hf hfp hp
  refine ⟨g, hg, hgp, LinearMap.ext fun w => ?_, hind⟩
  rw [component_apply, component_apply, hfφ, hgφ, J.target.coefficient_zero_extend,
    I.target.coefficient_zero_extend]

end InnerTangle

namespace DiscCut

variable {N N' : ℕ} {k : Fin (1 + N) → ℕ} {k' : Fin (1 + N') → ℕ} {A : ArcCode k 0}
  {A' : ArcCode k' 0} {D D' E E' : LinkDiagram} {C : DiscCut A D} {C' : DiscCut A D'}
  {B : DiscCut A' E} {B' : DiscCut A' E'}

/-- The map `g` has over the disc what the map `f` has: the same pieces and parity, it is pure
where that is, null exactly when that is, an equivalence and of a flat kind if that is. -/
structure CarriesMap (n : ℕ) (h : C.SharesPieces C')
    (f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain)
    (hB : B.SharesPieces B')
    (g : (replacement hB).marking.Chain →ₗ[ℚ] (replacement hB).marking'.Chain) : Prop where
  disc_eq : (⟨_, B.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨_, C.disc⟩
  disc_eq' : (⟨_, B'.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨_, C'.disc⟩
  parity_eq : resolutionParity E' - resolutionParity E = resolutionParity D' - resolutionParity D
  isPureMap : ∀ q, IsPureMap n q h f → IsPureMap n q hB g
  isNullHomotopic_iff : ∀ q, IsPureMap n q h f →
    ((replacement hB).IsNullHomotopic n (resolutionParity E' - resolutionParity E) q g ↔
      (replacement h).IsNullHomotopic n (resolutionParity D' - resolutionParity D) q f)
  isHomotopyEquivalence : IsPureMap n 0 h f →
    (replacement h).IsHomotopyEquivalence n (resolutionParity D' - resolutionParity D) f →
      (replacement hB).IsHomotopyEquivalence n (resolutionParity E' - resolutionParity E) g
  isFlatMap : ∀ (hn : 1 ≤ n) (side : Bool) q, IsFlatMap hn side q h f → IsFlatMap hn side q hB g

lemma CarriesMap.trans {N'' : ℕ} {k'' : Fin (1 + N'') → ℕ} {A'' : ArcCode k'' 0}
    {F F' : LinkDiagram} {M : DiscCut A'' F} {M' : DiscCut A'' F'} {n : ℕ}
    {h : C.SharesPieces C'} {f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain}
    {hB : B.SharesPieces B'}
    {g : (replacement hB).marking.Chain →ₗ[ℚ] (replacement hB).marking'.Chain}
    {hM : M.SharesPieces M'}
    {u : (replacement hM).marking.Chain →ₗ[ℚ] (replacement hM).marking'.Chain}
    (h₁ : CarriesMap n h f hB g) (h₂ : CarriesMap n hB g hM u) : CarriesMap n h f hM u where
  disc_eq := h₂.disc_eq.trans h₁.disc_eq
  disc_eq' := h₂.disc_eq'.trans h₁.disc_eq'
  parity_eq := h₂.parity_eq.trans h₁.parity_eq
  isPureMap q hq := h₂.isPureMap q (h₁.isPureMap q hq)
  isNullHomotopic_iff q hq :=
    (h₂.isNullHomotopic_iff q (h₁.isPureMap q hq)).trans (h₁.isNullHomotopic_iff q hq)
  isHomotopyEquivalence hq he :=
    h₂.isHomotopyEquivalence (h₁.isPureMap 0 hq) (h₁.isHomotopyEquivalence hq he)
  isFlatMap hn side q hq := h₂.isFlatMap hn side q (h₁.isFlatMap hn side q hq)

variable {n : ℕ} {h : C.SharesPieces C'} {hB : B.SharesPieces B'}
  {f : (replacement h).marking.Chain →ₗ[ℚ] (replacement h).marking'.Chain}
  {g : (replacement hB).marking.Chain →ₗ[ℚ] (replacement hB).marking'.Chain} {q : ℤ}

/-- A pure map that acts on the pieces over the disc as a pure map does is carried from it. -/
theorem carriesMap_of_component
    (e : (⟨_, B.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨_, C.disc⟩)
    (e' : (⟨_, B'.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨_, C'.disc⟩)
    (hp : resolutionParity E' - resolutionParity E = resolutionParity D' - resolutionParity D)
    (hf : IsPureMap n q h f) (hg : IsPureMap n q hB g)
    (hc : HEq ((innerTangle hB).component hg.1.1 0) ((innerTangle h).component hf.1.1 0)) :
    CarriesMap n h f hB g := by
  have key : ∀ p', p' = resolutionParity E' - resolutionParity E →
      ∀ (hf₁ : (replacement h).IsChainMap n p' q f) (hg₁ : (replacement hB).IsChainMap n p' q g),
      HEq ((innerTangle hB).component hg₁.1 0) ((innerTangle h).component hf₁.1 0) →
        CarriesMap n h f hB g := by
    intro p' hp' hf₁ hg₁ hc
    have k := fun {q'} (hq : IsPureMap n q' h f) =>
      (innerTangle h).kinds_of_component (innerTangle hB) e e' hf₁ hg₁ hg.2 hc (q' := q')
        (by rw [hp', hp]; exact hq.1) hq.2
    subst hp'
    refine ⟨e, e', hp, fun q hq => ⟨(k hq).1, hg.2⟩, fun q hq => ?_, fun hq he => ?_,
      fun hn side q hq => ?_⟩
    · exact (k hq).2.1.trans (by rw [hp])
    · exact (k hq).2.2.1 rfl (by rw [hp]; exact he)
    · obtain ⟨hq, hflat⟩ := hq
      refine ⟨⟨(k hq).1, hg.2⟩, (k hq).2.2.2 hn side (k hq).1 ?_⟩
      convert hflat using 2
  exact key _ rfl (by rw [hp]; exact hf.1) hg.1
    (hc.trans (heq_of_eq (LinearMap.ext fun _ => rfl)))

/-- A pure map is carried to a replacement over the disc that induces alike, with the same maps in
homology. -/
theorem exists_carriesMap {B : DiscCut A' D} {B' : DiscCut A' D'} {hB : B.SharesPieces B'} {b : ℕ}
    {T T' : VirtualTangleDiagram b} {I : InnerTangle (replacement h) (minimal T) (minimal T')}
    {J : InnerTangle (replacement hB) (minimal T) (minimal T')}
    (eC : (⟨_, C.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T⟩)
    (eC' : (⟨_, C'.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T'⟩)
    (eB : (⟨_, B.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T⟩)
    (eB' : (⟨_, B'.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T'⟩)
    (hI : HEq I (innerTangle h)) (hJ : HEq J (innerTangle hB)) (hIJ : I.InducesAlike J)
    (hf : IsPureMap n q h f) :
    ∃ g, CarriesMap n h f hB g ∧ IsPureMap n q hB g ∧
      ∀ ψ : GradedMap n D D', (replacement hB).Induces n q g ψ ↔
        (replacement h).Induces n q f ψ := by
  have key : ∀ {b₁ : ℕ} {U U' : VirtualTangleDiagram b₁} {L : DiagramMatching D D'}
      {I₁ : InnerTangle L (minimal U) (minimal U')} {I₂ : InnerTangle L (minimal T) (minimal T')}
      {u : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {p : ZMod 2} (hu : L.IsChainMap n p q u),
      (⟨b₁, U⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T⟩ →
      (⟨b₁, U'⟩ : Σ b, VirtualTangleDiagram b) = ⟨b, T'⟩ → HEq I₂ I₁ →
      (I₂.source.IsPure I₂.target u ↔ I₁.source.IsPure I₁.target u) ∧
        HEq (I₂.component hu.1 0) (I₁.component hu.1 0) := by
    intro b₁ U U' L I₁ I₂ u p hu e e' hI
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    obtain ⟨-, e'⟩ := Sigma.mk.inj_iff.1 e'
    obtain rfl := eq_of_heq e'
    obtain rfl := eq_of_heq hI
    exact ⟨Iff.rfl, HEq.rfl⟩
  obtain ⟨g, hg, hgp, hc, hind⟩ := hIJ.exists_isPure_component hf.1
    ((key hf.1 eC eC' hI).1.2 hf.2) (add_sub_cancel _ _)
  refine ⟨g, carriesMap_of_component (eB.trans eC.symm) (eB'.trans eC'.symm) rfl hf
    ⟨hg, (key hg eB eB' hJ).1.1 hgp⟩ ?_, ⟨hg, (key hg eB eB' hJ).1.1 hgp⟩, hind⟩
  exact (key hg eB eB' hJ).2.symm.trans ((heq_of_eq hc).trans (key hf.1 eC eC' hI).2)

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
