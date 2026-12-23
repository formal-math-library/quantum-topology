import Canon.Lemmas.MainEquivalence.Reducible.MapsFromWords
import Canon.MainEquivalence.LeviTransfer

/-!
# Maps from words along functors

Let functors `J d` take the objects of one category to those of another one, and let words have maps
to the objects of both.  Natural bijections between the maps from words to an object and those to
its value under `J d`, for the words of degree `d`, give a transfer of the maps from words if the
maps from words are those from the values of a functor on sheaves.

## Main definitions

* `SatakeTheory.MainEquivalence.WordMaps.IsoAlong`: natural bijections along functors.
* `SatakeTheory.MainEquivalence.WordMaps.IsoAlong.leviTransfer`: their transfers.
-/

open CategoryTheory Function

namespace SatakeTheory.MainEquivalence.WordMaps

variable {𝔚 𝒞 𝒩 : Type*} [Quiver 𝔚] [Category* 𝒞] [Category* 𝒩] {v : 𝔚 → 𝔚} {W' : 𝒞 ⥤ 𝒞}
  {Λ' : 𝒩 ⥤ 𝒩}

/-- **Natural bijections along functors** `J d`, for the words with `E d a` and the objects of
`𝒪 d`. -/
structure IsoAlong (A : WordMaps 𝔚 v W') (B : WordMaps 𝔚 v Λ') (J : ℕ → 𝒞 ⥤ 𝒩)
    (τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d) (𝒪 : ℕ → ObjectProperty 𝒞) (E : ℕ → 𝔚 → Prop) where
  /-- The bijection for a word and an object. -/
  equiv {d : ℕ} {a : 𝔚} {T : 𝒞} (h : E d a) (hT : 𝒪 d T) : A.Hom a T ≃ B.Hom a ((J d).obj T)
  equiv_comp {d : ℕ} {a : 𝔚} {T T' : 𝒞} (h : E d a) (hT : 𝒪 d T) (hT' : 𝒪 d T') (r : A.Hom a T)
    (f : T ⟶ T') : equiv h hT' (A.comp r f) = B.comp (equiv h hT r) ((J d).map f)
  equiv_map {d : ℕ} {a b : 𝔚} (h : E d a) (h' : E d b) (i : a ⟶ b) {T : 𝒞} (hT : 𝒪 d T)
    (r : A.Hom b T) : equiv h hT (A.map i r) = B.map i (equiv h' hT r)
  equiv_step {d : ℕ} {a : 𝔚} {T : 𝒞} (h : E d a) (h' : E (d + 1) (v a)) (hT : 𝒪 (d + 1) T)
    (hT' : 𝒪 d (W'.obj T)) (r : A.Hom (v a) T) :
    equiv h hT' (A.step r) = B.comp (B.step (equiv h' hT r)) ((τ d).app T)

namespace IsoAlong

variable {A A' : WordMaps 𝔚 v W'} {B B' : WordMaps 𝔚 v Λ'} {J : ℕ → 𝒞 ⥤ 𝒩}
  {τ : ∀ d, J (d + 1) ⋙ Λ' ⟶ W' ⋙ J d} {𝒪 : ℕ → ObjectProperty 𝒞} {E E' : ℕ → 𝔚 → Prop}

/-- Bijections along functors, for fewer words. -/
def mono (θ : IsoAlong A B J τ 𝒪 E) (hE : ∀ {d a}, E' d a → E d a) : IsoAlong A B J τ 𝒪 E' where
  equiv h := θ.equiv (hE h)
  equiv_comp h := θ.equiv_comp (hE h)
  equiv_map h h' := θ.equiv_map (hE h) (hE h')
  equiv_step h h' := θ.equiv_step (hE h) (hE h')

/-- Bijections along functors, after and before natural bijections. -/
def trans (φ : A'.Iso A 𝒪 E) (θ : IsoAlong A B J τ 𝒪 E) (ψ : B.Iso B' (fun _ => ⊤) E) :
    IsoAlong A' B' J τ 𝒪 E where
  equiv h hT := (φ.equiv h hT).trans ((θ.equiv h hT).trans (ψ.equiv h trivial))
  equiv_comp h hT hT' r f := by
    simp [φ.equiv_comp h hT hT', θ.equiv_comp h hT hT',
      ψ.equiv_comp h (T := (J _).obj _) trivial trivial]
  equiv_map h h' i _ hT r := by simp [φ.equiv_map h h' i hT, θ.equiv_map h h' i hT,
    ψ.equiv_map h h' i (T := (J _).obj _) trivial]
  equiv_step {d a T} h h' hT hT' r := by
    change ψ.equiv h _ (θ.equiv h hT' (φ.equiv h hT' _)) = _
    rw [φ.equiv_step h h' hT hT', θ.equiv_step h h' hT hT',
      ψ.equiv_comp h (T := Λ'.obj ((J (d + 1)).obj T)) trivial trivial,
      ψ.equiv_step h h' (T := (J (d + 1)).obj T) trivial trivial]
    rfl

variable {𝒮 𝒮' : Type*} [Category* 𝒮] [Category* 𝒮'] {W : 𝒞 ⥤ 𝒞} {Λ : 𝒩 ⥤ 𝒩} {e : 𝒮 ⥤ 𝒞}
  {G : 𝔚 ⥤q 𝒮} {e' : 𝒮' ⥤ 𝒩} {G' : 𝔚 ⥤q 𝒮'} {adjW : W ⊣ W'}
  {μ : ∀ a, W.obj (e.obj (G.obj a)) ⟶ e.obj (G.obj (v a))} {adjΛ : Λ ⊣ Λ'}
  {μ' : ∀ a, Λ.obj (e'.obj (G'.obj a)) ⟶ e'.obj (G'.obj (v a))}
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)]

/-- **Transfers of the maps from words** to objects, from natural bijections with the maps to their
values. -/
noncomputable def leviTransfer [Limits.HasZeroMorphisms 𝒩]
    (φ : IsoAlong (ofSheaves e G adjW μ) (ofSheaves e' G' adjΛ μ') J τ 𝒪 E)
    (hW : ∀ {d T}, 𝒪 (d + 1) T → 𝒪 d (W'.obj T)) (R : ∀ d, 𝒩 ⥤ ℰ d)
    (hR : ∀ {d a}, E d a → ∀ Y, Bijective ((R d).map : (e'.obj (G'.obj a) ⟶ Y) → _))
    (S : ∀ d, ℰ (d + 1) ⥤ ℰ d) (σ : ∀ d, Λ' ⋙ R d ≅ R (d + 1) ⋙ S d) :
    LeviTransfer e G e' G' adjW μ μ' 𝒪 (fun d => J d ⋙ R d) E := by
  classical
  have hσ (d) {Y Y' : 𝒩} (f : Y ⟶ Y') : (σ d).hom.app Y ≫ (S d).map ((R (d + 1)).map f) =
      (R d).map (Λ'.map f) ≫ (σ d).hom.app Y' := ((σ d).hom.naturality f).symm
  let c (d : ℕ) (a : 𝔚) {T : 𝒞} (r : e.obj (G.obj a) ⟶ T) : e'.obj (G'.obj a) ⟶ (J d).obj T :=
    if h : E d a ∧ 𝒪 d T then φ.equiv h.1 h.2 r else 0
  have hc {d a} (h : E d a) {T} (hT : 𝒪 d T) (r) : c d a r = φ.equiv h hT r := dif_pos ⟨h, hT⟩
  let s (d : ℕ) {Y : 𝒩} {T : 𝒞}
      (r : (R (d + 1)).obj (Λ.obj Y) ⟶ (R (d + 1)).obj ((J (d + 1)).obj T)) :
      (R d).obj Y ⟶ (R d).obj ((J d).obj (W'.obj T)) :=
    (R d).map (adjΛ.unit.app Y) ≫ (σ d).hom.app _ ≫ (S d).map r ≫ (σ d).inv.app _ ≫
      (R d).map ((τ d).app T)
  have hs (d) {Y : 𝒩} {T : 𝒞} (g : Λ.obj Y ⟶ (J (d + 1)).obj T) :
      (R d).map (adjΛ.homEquiv _ _ g ≫ (τ d).app T) = s d ((R (d + 1)).map g) := by
    simp [s, Adjunction.homEquiv_unit, reassoc_of% (hσ d _)]
  exact {
    functor := R
    step := s
    step_comp := fun d {Y Y' T} hT f r => by
      have h := adjΛ.unit.naturality f
      dsimp at h
      dsimp only [s]
      rw [(S d).map_comp, Category.assoc, reassoc_of% (hσ d (Λ.map f)), ← Category.assoc,
        ← (R d).map_comp, ← h, (R d).map_comp, Category.assoc]
    value := fun d a {T} r => (R d).map (c d a r)
    isDualPair := fun {d a} h =>
      { bijective := fun {T} hT =>
          (funext (hc h hT) : (c d a : _ → (e'.obj (G'.obj a) ⟶ (J d).obj T)) = _) ▸
            (hR h _).comp (φ.equiv h hT).bijective
        map_comp := fun {T T'} hT hT' r f => by
          rw [hc h hT', hc h hT]
          exact (congrArg (R d).map (φ.equiv_comp h hT hT' r f)).trans ((R d).map_comp _ _) }
    value_map := fun {d a b} h h' i {T} hT r => by
      rw [hc h hT, hc h' hT]
      exact (congrArg (R d).map (φ.equiv_map h h' i hT r)).trans ((R d).map_comp _ _)
    value_step := fun {d a} h h' {T} hT r => by
      rw [hc h (hW hT), hc h' hT]
      refine (congrArg (R d).map (φ.equiv_step h h' hT (hW hT) r)).trans ?_
      exact (hs d _).trans (congrArg (s d) ((R (d + 1)).map_comp _ _)) }

end IsoAlong

end SatakeTheory.MainEquivalence.WordMaps
