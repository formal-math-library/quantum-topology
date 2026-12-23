/-
Substitution in both blocks of a universal pairing.
-/
import Canon.Lemmas.TensorCat.Suspension.Extension

/-!
# Boxes

A pairing is a crossed functor of two variables. It is universal when it is dense and every
crossed functor of two variables is a restriction along it. Substituting multilinear functors in
both variables of a universal pairing gives their box: a box of dense functors is dense, and a
crossed functor on it is a restriction as soon as its slices are.

## Main definitions and results

* `TensorCat.Suspension.Pairing`, `TensorCat.Suspension.Multi.IsUniversal`: universal pairings.
* `TensorCat.Suspension.Multi.box`: the box.
* `TensorCat.Suspension.Multi.isDense_box`, `TensorCat.Suspension.Multi.lifts_box`: its density
  and its restrictions.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- Functors of two variables commuting with both actions. -/
abbrev Pairing (X Y T : SemisimpleModuleCat.{v, u} k A) :=
  Multi ((ActionShape.leaf X).prod (ActionShape.leaf Y)) T

namespace Multi

variable {Sh₁ Sh₂ : ActionShape.{w, v, u} k A} {X Y P T : SemisimpleModuleCat.{v, u} k A}

/-- Substitution in both variables of a pairing. -/
def box (q : Pairing X Y T) (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) : Multi (Sh₁.prod Sh₂) T :=
  (q.flip.comapFst Ψ).flip.comapFst Φ

/-- Substitution of a transformation of pairings. -/
def boxHom {q q' : Pairing X Y T} (η : q ⟶ q') (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) :
    q.box Φ Ψ ⟶ q'.box Φ Ψ :=
  comapFstHom Φ (flipHom (comapFstHom Ψ (flipHom η)))

theorem boxHom_app {q q' : Pairing X Y T} (η : q ⟶ q') (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y)
    (i : Sh₁.I) (j : Sh₂.I) :
    (boxHom η Φ Ψ).nat.app (i, j) = η.nat.app (Φ.functor.obj i, Ψ.functor.obj j) := rfl

/-- Substitution of an isomorphism of pairings. -/
@[simps]
def boxIso {q q' : Pairing X Y T} (η : q ≅ q') (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) :
    q.box Φ Ψ ≅ q'.box Φ Ψ where
  hom := boxHom η.hom Φ Ψ
  inv := boxHom η.inv Φ Ψ
  hom_inv_id := Multi.hom_ext fun ij => hom_inv_app η (Φ.functor.obj ij.1, Ψ.functor.obj ij.2)
  inv_hom_id := Multi.hom_ext fun ij => inv_hom_app η (Φ.functor.obj ij.1, Ψ.functor.obj ij.2)

/-- Transport commutes with substitution in the first block. -/
def pushComapFst {T' : SemisimpleModuleCat.{v, u} k A} (H : T ⟶ T')
    (Ω : Multi ((ActionShape.leaf P).prod Sh₂) T) (Φ : Multi Sh₁ P) :
    pushObj H (Ω.comapFst Φ) ≅ (pushObj H Ω).comapFst Φ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t
    · change 𝟙 _ ≫ H.functor.map (Ω.functor.map (X := (_, i.2)) (Y := (_, i.2))
            ((Φ.lin s i.1 c).hom, 𝟙 i.2)) ≫ H.functor.map _ ≫ δᵣ H.functor _ c =
        (H.functor.map (Ω.functor.map (X := (_, i.2)) (Y := (_, i.2))
            ((Φ.lin s i.1 c).hom, 𝟙 i.2) ≫ (Ω.lin (.inl ()) (Φ.functor.obj i.1, i.2) c).hom) ≫
          δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
      simp
    · change 𝟙 _ ≫ (H.functor.map _ ≫ δᵣ H.functor _ c) =
        (H.functor.map _ ≫ δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- Transport commutes with exchange of the blocks. -/
def pushFlip {T' : SemisimpleModuleCat.{v, u} k A} (H : T ⟶ T')
    (Θ : Multi (Sh₁.prod Sh₂) T) : pushObj H Θ.flip ≅ (pushObj H Θ).flip :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    rcases s with s | t <;>
    · change 𝟙 _ ≫ (H.functor.map _ ≫ δᵣ H.functor _ c) =
        (H.functor.map _ ≫ δᵣ H.functor _ c) ≫ 𝟙 _ ⊵ᵣ c
      simp

/-- Substitution of an isomorphism. -/
def comapFstIso (Φ : Multi Sh₁ P) {Ω Ω' : Multi ((ActionShape.leaf P).prod Sh₂) T} (η : Ω ≅ Ω') :
    Ω.comapFst Φ ≅ Ω'.comapFst Φ where
  hom := comapFstHom Φ η.hom
  inv := comapFstHom Φ η.inv
  hom_inv_id := Multi.hom_ext fun ij => hom_inv_app η (Φ.functor.obj ij.1, ij.2)
  inv_hom_id := Multi.hom_ext fun ij => inv_hom_app η (Φ.functor.obj ij.1, ij.2)

/-- Exchange of the blocks of an isomorphism. -/
def flipIso {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (η : Θ ≅ Θ') : Θ.flip ≅ Θ'.flip where
  hom := flipHom η.hom
  inv := flipHom η.inv
  hom_inv_id := Multi.hom_ext fun ij => hom_inv_app η (ij.2, ij.1)
  inv_hom_id := Multi.hom_ext fun ij => inv_hom_app η (ij.2, ij.1)

/-- Transport commutes with boxes. -/
def pushBox {T' : SemisimpleModuleCat.{v, u} k A} (H : T ⟶ T') (q : Pairing X Y T)
    (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) : pushObj H (q.box Φ Ψ) ≅ (pushObj H q).box Φ Ψ :=
  pushComapFst H _ Φ ≪≫ comapFstIso Φ (pushFlip H _ ≪≫ flipIso (pushComapFst H _ Ψ ≪≫
    comapFstIso Ψ (pushFlip H q)))

theorem pushBox_hom_app {T' : SemisimpleModuleCat.{v, u} k A} (H : T ⟶ T') (q : Pairing X Y T)
    (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) (ij : Sh₁.I × Sh₂.I) :
    (pushBox H q Φ Ψ).hom.nat.app ij = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp only [Category.id_comp]

variable [BraidedCategory A]

/-- Exchanging the blocks turns a reversed braiding back. -/
theorem Crossed.of_flip {Θ : Multi (Sh₁.prod Sh₂) T}
    (h : @Crossed _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) Θ) : Θ.flip.Crossed :=
  fun t s j i d c => by
  change (Θ.lin (.inl s) (i, Sh₂.obj t j d) c).hom ≫ (Θ.lin (.inr t) (i, j) d).hom ⊵ᵣ c ≫
      (swap (Θ.functor.obj (i, j)) d c).hom =
    (Θ.lin (.inr t) (Sh₁.obj s i c, j) d).hom ≫ (Θ.lin (.inl s) (i, j) c).hom ⊵ᵣ d
  have h' := h s t i j c d
  rw [swap_reverseBraiding, Iso.symm_hom] at h'
  rw [← Category.assoc, ← h']
  simp

/-- Substitution in the second block, read with the blocks exchanged. -/
theorem Crossed.flip_comapFst {Ω : Multi (Sh₁.prod (ActionShape.leaf Y)) T} (h : Ω.Crossed)
    (Ψ : Multi Sh₂ Y) :
    @Crossed _ _ _ _ _ _ _ _ _ _ _ _ (reverseBraiding A) (Ω.flip.comapFst Ψ) :=
  have h' := h.flip
  letI := reverseBraiding A
  h'.comapFst Ψ

/-- A box in a crossed pairing is crossed. -/
theorem Crossed.box {q : Pairing X Y T} (h : q.Crossed) (Φ : Multi Sh₁ X) (Ψ : Multi Sh₂ Y) :
    (q.box Φ Ψ).Crossed :=
  (Crossed.of_flip (h.flip_comapFst Ψ)).comapFst Φ

/-- A universal pairing: crossed, dense, and every crossed pairing restricts from it. -/
structure IsUniversal (p : Pairing X Y P) : Prop where
  crossed : p.Crossed
  dense : p.IsDense
  lifts {T : SemisimpleModuleCat.{v, u} k A} (q : Pairing X Y T) : q.Crossed → p.Lifts q

omit [BraidedCategory A] in
/-- Substitution of dense functors in both variables is fully faithful. -/
theorem box_ext {Φ : Multi Sh₁ X} (hΦ : Φ.IsDense) {Ψ : Multi Sh₂ Y} (hΨ : Ψ.IsDense)
    {q q' : Pairing X Y T} {η θ : q ⟶ q'}
    (h : ∀ i j, η.nat.app (Φ.functor.obj i, Ψ.functor.obj j) =
      θ.nat.app (Φ.functor.obj i, Ψ.functor.obj j)) : η = θ := by
  have h₁ : flipHom (comapFstHom Ψ (flipHom η)) = flipHom (comapFstHom Ψ (flipHom θ)) :=
    comapFst_ext hΦ h
  have h₂ : flipHom η = flipHom θ := comapFst_ext hΨ fun j x =>
    congrArg (fun t : (q.flip.comapFst Ψ).flip ⟶ (q'.flip.comapFst Ψ).flip => t.nat.app (x, j)) h₁
  exact Multi.hom_ext fun ij => congrArg (fun t : q.flip ⟶ q'.flip => t.nat.app (ij.2, ij.1)) h₂

/-- Substitution of dense functors in both variables is full on crossed pairings. -/
theorem exists_boxHom_eq {Φ : Multi Sh₁ X} (hΦ : Φ.IsDense) {Ψ : Multi Sh₂ Y} (hΨ : Ψ.IsDense)
    {q q' : Pairing X Y T} (hq : q.Crossed) (hq' : q'.Crossed)
    (t : q.box Φ Ψ ⟶ q'.box Φ Ψ) : ∃ η : q ⟶ q', boxHom η Φ Ψ = t := by
  obtain ⟨η₁, hη₁⟩ := exists_comapFst_preimage hΦ
    (Crossed.of_flip (hq.flip_comapFst Ψ))
    (Crossed.of_flip (hq'.flip_comapFst Ψ)) t
  have h₁ := hq.flip
  have h₂ := hq'.flip
  obtain ⟨η₂, hη₂⟩ := letI := reverseBraiding A
    exists_comapFst_preimage hΨ h₁ h₂
      ((flipFlip _).inv ≫ flipHom η₁ ≫ (flipFlip _).hom)
  refine ⟨(flipFlip q).inv ≫ flipHom η₂ ≫ (flipFlip q').hom, Multi.hom_ext fun ij => ?_⟩
  change 𝟙 _ ≫ η₂.nat.app (Ψ.functor.obj ij.2, Φ.functor.obj ij.1) ≫ 𝟙 _ = t.nat.app ij
  have e₂ : η₂.nat.app (Ψ.functor.obj ij.2, Φ.functor.obj ij.1) =
      𝟙 _ ≫ η₁.nat.app (Φ.functor.obj ij.1, ij.2) ≫ 𝟙 _ :=
    congrArg (fun t => Multi.Hom.nat t |>.app (ij.2, Φ.functor.obj ij.1)) hη₂
  have e₁ : η₁.nat.app (Φ.functor.obj ij.1, ij.2) = t.nat.app ij :=
    congrArg (fun t => Multi.Hom.nat t |>.app ij) hη₁
  rw [e₂, e₁]
  exact (Category.id_comp _).trans ((Category.comp_id _).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- A box of dense functors in a universal pairing is dense. -/
theorem isDense_box {p : Pairing X Y P} (hc : p.Crossed) (hp : p.IsDense) {Φ : Multi Sh₁ X}
    (hΦ : Φ.IsDense) {Ψ : Multi Sh₂ Y} (hΨ : Ψ.IsDense) : (p.box Φ Ψ).IsDense where
  faithful T := ⟨fun {F G η θ} h => hp.hom_ext fun ij => by
    refine congrArg (fun t : pushObj F p ⟶ pushObj G p => t.nat.app ij)
      (box_ext hΦ hΨ (η := pushMap η p) (θ := pushMap θ p) fun i j => ?_)
    exact congrArg (fun t : pushObj F (p.box Φ Ψ) ⟶ pushObj G (p.box Φ Ψ) => t.nat.app (i, j)) h⟩
  full T := ⟨fun {F G} t => by
    obtain ⟨η, hη⟩ := exists_boxHom_eq hΦ hΨ (hc.pushObj F) (hc.pushObj G)
      ((pushBox F p Φ Ψ).inv ≫ t ≫ (pushBox G p Φ Ψ).hom)
    refine ⟨hp.lift η, Multi.hom_ext fun ij => ?_⟩
    change (hp.lift η).1.app (p.functor.obj (Φ.functor.obj ij.1, Ψ.functor.obj ij.2)) =
      t.nat.app ij
    rw [IsDense.lift_app, ← boxHom_app η Φ Ψ, hη]
    have hF : (pushBox F p Φ Ψ).inv.nat.app ij = 𝟙 _ := by
      have := inv_hom_app (pushBox F p Φ Ψ) ij
      rw [pushBox_hom_app] at this
      exact (Category.comp_id _).symm.trans this
    change (pushBox F p Φ Ψ).inv.nat.app ij ≫ t.nat.app ij ≫ (pushBox G p Φ Ψ).hom.nat.app ij = _
    rw [hF, pushBox_hom_app]
    exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- A crossed functor is a restriction along a box as soon as its slices in the first block are
restrictions and, after extension, so are those in the second. -/
theorem lifts_box {p : Pairing X Y P} (hp : p.IsUniversal) {Φ : Multi Sh₁ X} (hΦ : Φ.IsDense)
    {Ψ : Multi Sh₂ Y} (hΨ : Ψ.IsDense) {Θ : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed)
    (hl : ∀ j, Φ.Lifts (Θ.left j))
    (hr : ∀ Ω : Multi ((ActionShape.leaf X).prod Sh₂) T,
      Ω.Crossed → Nonempty (Ω.comapFst Φ ≅ Θ) → ∀ x, Ψ.Lifts (Ω.right x)) :
    (p.box Φ Ψ).Lifts Θ := by
  obtain ⟨Ω, hΩ, ⟨e⟩⟩ := exists_comapFst_iso hΦ h hl
  have hΩf := hΩ.flip
  obtain ⟨Ω', hΩ', ⟨e'⟩⟩ := letI := reverseBraiding A
    exists_comapFst_iso hΨ hΩf fun x => by
      obtain ⟨F, ⟨i⟩⟩ := hr Ω hΩ ⟨e⟩ x
      refine ⟨F, ⟨i ≪≫ isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm) fun t j c => ?_⟩⟩
      change 𝟙 _ ≫ (Ω.lin (.inr t) (x, j) c).hom = (Ω.lin (.inr t) (x, j) c).hom ≫ 𝟙 _ ⊵ᵣ c
      simp
  obtain ⟨F, ⟨i⟩⟩ := hp.lifts Ω'.flip (Crossed.of_flip hΩ')
  exact ⟨F, ⟨pushBox F p Φ Ψ ≪≫ boxIso i Φ Ψ ≪≫ comapFstIso Φ (flipIso
    (comapFstIso Ψ (flipFlip Ω') ≪≫ e') ≪≫ flipFlip Ω) ≪≫ e⟩⟩

end Multi

end TensorCat.Suspension

end
