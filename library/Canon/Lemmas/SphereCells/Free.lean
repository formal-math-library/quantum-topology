import Canon.AlgebraicTopology.Spectrum.CellularChains
import Canon.Lemmas.SphereCells.Function

/-!
# Free spectra and their cones

A spectrum `E` is free on a based space `X` at the level `V` if its maps to a spectrum `Y` are the
based maps `X → Y_V`. The smash product of `E` with a locally compact space `K` is then free on
`X ∧ K` at `V`, so the spectrum that is free at `V` on the quotient of `X ∧ I` by `X` is the cofiber
of `E` in its cone.

## Main definitions and results

* `CoordinateFree.IsCollapse`: the maps that identify the points of a set and nothing else.
* `CoordinateFree.IsFreeAt`: free spectra on a based space at a level.
* `CoordinateFree.IsFreeAt.nonempty_smashWithSpace`: the smash product of a free spectrum with a
  locally compact space exists if the free spectrum on the smash product of spaces does.
* `CoordinateFree.IsFreeAt.exists_isPushout`: the cofiber of a free spectrum in its cone.
-/

universe u v w

open CategoryTheory Limits OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree

/-- `κ` sends the points of `S` to `y₀`, and identifies nothing else. -/
structure IsCollapse {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
    (κ : C(P, Q)) (S : Set P) (y₀ : Q) : Prop where
  isQuotientMap : IsQuotientMap κ
  map_eq_iff (p : P) : κ p = y₀ ↔ p ∈ S
  injOn : Set.InjOn κ Sᶜ

/-- A map that is constant on `S` factors through the collapse of `S`. -/
theorem IsCollapse.exists_lift {P : Type v} {Q : Type w} [TopologicalSpace P] [TopologicalSpace Q]
    {κ : C(P, Q)} {S : Set P} {y₀ : Q} (hκ : IsCollapse κ S y₀) {Z : Type*} [TopologicalSpace Z]
    {z₀ : Z} (φ : C(P, Z)) (hφ : ∀ p ∈ S, φ p = z₀) :
    ∃ ψ : ContinuousMap.BasedMap y₀ z₀, ∀ p, ψ.1 (κ p) = φ p := by
  have h (p q : P) (hpq : κ p = κ q) : φ p = φ q := by
    by_cases hp : p ∈ S
    · have hq : q ∈ S := (hκ.map_eq_iff q).1 (hpq.symm.trans ((hκ.map_eq_iff p).2 hp))
      rw [hφ p hp, hφ q hq]
    · exact congrArg φ (hκ.injOn hp
        (fun hq => hp ((hκ.map_eq_iff p).1 (hpq.trans ((hκ.map_eq_iff q).2 hq)))) hpq)
  have hlift (p : P) : hκ.isQuotientMap.lift φ h (κ p) = φ p :=
    DFunLike.congr_fun (hκ.isQuotientMap.lift_comp φ h) p
  obtain ⟨p, rfl⟩ := hκ.isQuotientMap.surjective y₀
  exact ⟨⟨hκ.isQuotientMap.lift φ h, (hlift p).trans (hφ p ((hκ.map_eq_iff p).1 rfl))⟩, hlift⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- `E` is free on the based space `(X, x₀)` at the level `V`: its maps to a spectrum `Y` are the
based maps `X → Y_V`. -/
structure IsFreeAt (E : Spectrum.{u, w} A) {V : A} {X : Type v} [TopologicalSpace X] {x₀ : X}
    (ε : ContinuousMap.BasedMap x₀ (E.obj.base V)) : Prop where
  hom_ext {Y : Spectrum.{u, w} A} {f g : E ⟶ Y}
    (h : ∀ x, f.hom.map V (ε.1 x) = g.hom.map V (ε.1 x)) : f = g
  exists_hom {Y : Spectrum.{u, w} A} (φ : ContinuousMap.BasedMap x₀ (Y.obj.base V)) :
    ∃ f : E ⟶ Y, ∀ x, f.hom.map V (ε.1 x) = φ.1 x

namespace IsFreeAt

variable {E : Spectrum.{u, w} A} {V : A} {X : Type v} [TopologicalSpace X] {x₀ : X}
  {ε : ContinuousMap.BasedMap x₀ (E.obj.base V)} {K : Type} [TopologicalSpace K]
  [LocallyCompactSpace K] {k₀ : K}

/-- Pairings of a free spectrum with a locally compact space agree once they agree on `X`. -/
theorem pairing_ext (hE : IsFreeAt E ε) {Y : Spectrum.{u, w} A}
    {g g' : SpacePairingHom E.obj k₀ Y.obj}
    (h : ∀ x k, g.map V (ε.1 x, k) = g'.map V (ε.1 x, k)) : g = g' := by
  have e : (ObjectProperty.homMk g.curry : E ⟶ ⟨_, isSpectrum_function Y k₀⟩) =
      ObjectProperty.homMk g'.curry :=
    hE.hom_ext fun x => Subtype.ext (ContinuousMap.ext fun k => h x k)
  refine SpacePairingHom.ext (funext fun W => ContinuousMap.ext fun p => ?_)
  exact congrArg (fun f : E ⟶ ⟨_, isSpectrum_function Y k₀⟩ => (f.hom.map W p.1).1 p.2) e

/-- A map on `X × K` that collapses the wedge extends to a pairing of the free spectrum on `X`
with `K`. -/
theorem exists_pairing (hE : IsFreeAt E ε) {Y : Spectrum.{u, w} A} (φ : C(X × K, Y.obj.space V))
    (h₁ : ∀ k, φ (x₀, k) = Y.obj.base V) (h₂ : ∀ x, φ (x, k₀) = Y.obj.base V) :
    ∃ g : SpacePairingHom E.obj k₀ Y.obj, ∀ x k, g.map V (ε.1 x, k) = φ (x, k) := by
  obtain ⟨f, hf⟩ := hE.exists_hom (Y := ⟨_, isSpectrum_function Y k₀⟩)
    ⟨⟨fun x => ⟨φ.curry x, h₂ x⟩, φ.curry.continuous.subtype_mk _⟩,
      Subtype.ext (ContinuousMap.ext h₁)⟩
  exact ⟨.ofHom f.hom, fun x k => congrArg (fun l => l.1 k) (hf x)⟩

/-- Maps out of the smash product of the free spectrum on `X` with `K` agree once they agree on
`X × K`. -/
theorem smash_hom_ext (hE : IsFreeAt E ε) (C : SmashWithSpace.{u, 0, w} E k₀)
    {Y : Spectrum.{u, w} A} {f g : C.spectrum ⟶ Y}
    (h : ∀ x k, f.hom.map V (C.unit.map V (ε.1 x, k)) = g.hom.map V (C.unit.map V (ε.1 x, k))) :
    f = g := by
  have e : C.unit.comp f.hom = C.unit.comp g.hom := hE.pairing_ext h
  obtain ⟨_, -, hu⟩ := C.universal Y (C.unit.comp f.hom)
  exact (hu f fun _ => rfl).trans (hu g fun W => by rw [e]; rfl).symm

/-- A map on `X × K` that collapses the wedge extends to the smash product of the free spectrum on
`X` with `K`. -/
theorem exists_smash_hom (hE : IsFreeAt E ε) (C : SmashWithSpace.{u, 0, w} E k₀)
    {Y : Spectrum.{u, w} A} (φ : C(X × K, Y.obj.space V))
    (h₁ : ∀ k, φ (x₀, k) = Y.obj.base V) (h₂ : ∀ x, φ (x, k₀) = Y.obj.base V) :
    ∃ f : C.spectrum ⟶ Y, ∀ x k, f.hom.map V (C.unit.map V (ε.1 x, k)) = φ (x, k) := by
  obtain ⟨g, hg⟩ := hE.exists_pairing φ h₁ h₂
  obtain ⟨f, hf, -⟩ := C.universal Y g
  exact ⟨f, fun x k => (DFunLike.congr_fun (hf V) (ε.1 x, k)).trans (hg x k)⟩

/-- The free spectrum on the smash product of `X` and `K` is the smash product with `K` of the free
spectrum on `X`. -/
theorem nonempty_smashWithSpace (hE : IsFreeAt E ε) {X₁ : Type*} [TopologicalSpace X₁] {x₁ : X₁}
    {E₁ : Spectrum.{u, w} A} {ε₁ : ContinuousMap.BasedMap x₁ (E₁.obj.base V)} (h₁ : IsFreeAt E₁ ε₁)
    {κ : C(X × K, X₁)} (hκ : IsCollapse κ {p | p.1 = x₀ ∨ p.2 = k₀} x₁) :
    Nonempty (SmashWithSpace.{u, 0, w} E k₀) := by
  have hbase (p : X × K) (hp : p.1 = x₀ ∨ p.2 = k₀) : ε₁.1 (κ p) = E₁.obj.base V :=
    (congrArg ε₁.1 ((hκ.map_eq_iff p).2 hp)).trans ε₁.2
  obtain ⟨η, hη⟩ := hE.exists_pairing (ε₁.1.comp κ) (fun k => hbase (x₀, k) (.inl rfl))
    fun x => hbase (x, k₀) (.inr rfl)
  refine ⟨⟨E₁, η, fun Y g => ?_⟩⟩
  obtain ⟨ψ, hψ⟩ := hκ.exists_lift ((g.map V).comp (ε.1.prodMap (.id K))) (z₀ := Y.obj.base V) <| by
    rintro ⟨x, k⟩ (rfl | rfl)
    · exact (congrArg (fun e => g.map V (e, k)) ε.2).trans (g.map_base_left V k)
    · exact g.map_base_right V _
  obtain ⟨f, hf⟩ := h₁.exists_hom ψ
  refine ⟨f, fun W => ?_, fun f' hf' => h₁.hom_ext fun y => ?_⟩
  · refine congrArg (fun g : SpacePairingHom E.obj k₀ Y.obj => g.map W)
      (hE.pairing_ext (g := η.comp f.hom) fun x k => ?_)
    exact (congrArg (f.hom.map V) (hη x k)).trans ((hf _).trans (hψ (x, k)))
  · obtain ⟨⟨x, k⟩, rfl⟩ := hκ.isQuotientMap.surjective y
    refine ((congrArg (f'.hom.map V) (hη x k)).symm.trans ?_).trans
      ((hf _).trans (hψ (x, k))).symm
    exact DFunLike.congr_fun (hf' V) (ε.1 x, k)

/-- **The cofiber of a free spectrum in its cone.** The spectrum that is free at `V` on the quotient
of `X ∧ I` by the end `X` is the pushout of the cone of the free spectrum on `X` along the map to
zero. -/
theorem exists_isPushout (hE : IsFreeAt E ε) (C : SmashWithSpace.{u, 0, w} E (1 : I))
    {i : E ⟶ C.spectrum} (hi : ∀ e, i.hom.map V e = C.unit.map V (e, 0)) {X' : Type*}
    [TopologicalSpace X'] {x' : X'} {E' : Spectrum.{u, w} A}
    {ε' : ContinuousMap.BasedMap x' (E'.obj.base V)} (hE' : IsFreeAt E' ε') {κ : C(X × I, X')}
    (hκ : IsCollapse κ {p | p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1} x') {Z : Spectrum.{u, w} A}
    (hZ : IsZero Z) : ∃ q : C.spectrum ⟶ E', IsPushout (hZ.from_ E) i (hZ.to_ E') q := by
  have hbase (p : X × I) (hp : p.1 = x₀ ∨ p.2 = 0 ∨ p.2 = 1) : ε'.1 (κ p) = E'.obj.base V :=
    (congrArg ε'.1 ((hκ.map_eq_iff p).2 hp)).trans ε'.2
  obtain ⟨q, hq⟩ := hE.exists_smash_hom C (ε'.1.comp κ) (fun t => hbase (x₀, t) (.inl rfl))
    fun x => hbase (x, 1) (.inr (.inr rfl))
  have hzero {Y : Spectrum.{u, w} A} (z : Z ⟶ Y) (e : E.obj.space V) :
      (hZ.from_ E ≫ z).hom.map V e = Y.obj.base V := by
    rw [hZ.eq_of_src z (ObjectProperty.homMk (Prespectrum.constHom Z.obj Y.obj))]
    rfl
  have hw : hZ.from_ E ≫ hZ.to_ E' = i ≫ q := hE.hom_ext fun x => by
    rw [hzero]
    exact ((congrArg (q.hom.map V) (hi _)).trans ((hq x 0).trans (hbase _ (.inr (.inl rfl))))).symm
  have hext {Y : Spectrum.{u, w} A} {m m' : E' ⟶ Y} (h : q ≫ m = q ≫ m') : m = m' :=
    hE'.hom_ext fun y => by
      obtain ⟨⟨x, t⟩, rfl⟩ := hκ.isQuotientMap.surjective y
      have e := congrArg (fun f : C.spectrum ⟶ Y => f.hom.map V (C.unit.map V (ε.1 x, t))) h
      exact ((congrArg (m.hom.map V) (hq x t)).symm.trans e).trans
        (congrArg (m'.hom.map V) (hq x t))
  have key (s : PushoutCocone (hZ.from_ E) i) : ∃ d : E' ⟶ s.pt, q ≫ d = s.inr := by
    obtain ⟨ψ, hψ⟩ := hκ.exists_lift (z₀ := s.pt.obj.base V)
      ((s.inr.hom.map V).comp ((C.unit.map V).comp (ε.1.prodMap (.id I)))) <| by
        rintro ⟨x, t⟩ (rfl | rfl | rfl)
        · refine (congrArg (s.inr.hom.map V) ?_).trans (s.inr.hom.map_base V)
          exact (congrArg (fun e => C.unit.map V (e, t)) ε.2).trans (C.unit.map_base_left V t)
        · refine (congrArg (s.inr.hom.map V) (hi (ε.1 x)).symm).trans ?_
          exact (congrArg (fun f : E ⟶ s.pt => f.hom.map V (ε.1 x)) s.condition).symm.trans
            (hzero _ _)
        · exact (congrArg (s.inr.hom.map V) (C.unit.map_base_right V _)).trans
            (s.inr.hom.map_base V)
    obtain ⟨d, hd⟩ := hE'.exists_hom ψ
    exact ⟨d, hE.smash_hom_ext C fun x t =>
      (congrArg (d.hom.map V) (hq x t)).trans ((hd _).trans (hψ (x, t)))⟩
  choose d hd using key
  exact ⟨q, ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw d (fun _ => hZ.eq_of_src _ _) hd
    fun s m _ hm => hext (hm.trans (hd s).symm)⟩⟩⟩

end IsFreeAt

end CoordinateFree
