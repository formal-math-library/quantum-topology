import Canon.Lemmas.Supergeometry.Line.SpinTransport

/-!
# The Fock spaces of bordisms

## Main definitions

* `Supermanifold.LineBordism.Map.IsFibrewise.fock`, `IsGluing.fock`, `Map.IsUnion.fock`: the maps of
  Fock spaces that belong to isometries, to gluing and to disjoint unions.
-/

open TopologicalSpace Set Filter Topology FurtherTheory

noncomputable section

namespace Supermanifold.LineBordism

open LineFamily

variable {S S' S'' : Supermanifold.{0}} {f : Hom S' S} {g : Hom S'' S'} (n : ℤ)

section Map

variable {Y₀'' Y₁'' : LineObject S''} {Y₀' Y₁' : LineObject S'} {Y₀ Y₁ : LineObject S}
  {B'' : LineBordism Y₀'' Y₁''} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}

/-- The pull-back of the Fock spaces along a fibrewise invertible map. -/
def Map.IsFibrewise.fock {φ : Map f B' B} (h : φ.IsFibrewise) (t : S'.space) :
    B.Fock n (f t) →ₗ[ℝ] B'.Fock n t :=
  ((h.pieces t).copies n).iso.symm.map

theorem Map.IsFibrewise.bijective_fock {φ : Map f B' B} (h : φ.IsFibrewise) (t : S'.space) :
    Function.Bijective (h.fock n t) :=
  Fock.Iso.bijective_map _

theorem Map.IsFibrewise.fock_parity {φ : Map f B' B} (h : φ.IsFibrewise) (t : S'.space)
    (v : B.Fock n (f t)) :
    h.fock n t (Fock.Pieces.parity _ v) = Fock.Pieces.parity _ (h.fock n t v) :=
  (Fock.Iso.parity_map _ v).symm

theorem Map.IsFibrewise.eventually_fock_transport {φ : Map f B' B} (h : φ.IsFibrewise)
    (t : S'.space) : ∀ᶠ u in 𝓝 t, ∀ v : B.Fock n (f t),
      h.fock n u (B.transport n (f t) (f u) v) = B'.transport n t u (h.fock n t v) := by
  filter_upwards [B'.eventually_exists_isTransport t,
    f.toContinuousMap.continuous.continuousAt.eventually (B.eventually_exists_isTransport (f t)),
    eventually_isNear_spinMap φ.isIsometric B'.isFibrewiseConnected B'.isProperMap_core
      B.isFibrewiseConnected B.isProperMap_core t] with u ⟨ψ, hψ⟩ ⟨χ, hχ⟩ k v
  rw [hψ.transport_eq n, hχ.transport_eq n]
  refine Fock.Iso.symm_map_comm ?_ v
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) ((hχ.piece _ _).1 (k _ _ ((hψ.piece _ _).2 rfl)))

theorem Map.IsFibrewise.fock_id (h : (Map.id B).IsFibrewise) (s : S.space) (v : B.Fock n s) :
    h.fock n s v = v := by
  refine Fock.Iso.symm_map_eq (Fock.Iso.map_eq_self ?_ v)
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (spinMap_id (Map.id B).isIsometric rfl s x)

theorem Map.IsFibrewise.fock_comp {φ : Map f B' B} {ψ : Map g B'' B'} (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (h : (φ.comp ψ).IsFibrewise) (t : S''.space) (v : B.Fock n (f (g t))) :
    h.fock n t v = hψ.fock n t (hφ.fock n (g t) v) := by
  refine Fock.Iso.symm_map_eq ((Fock.Iso.map_map (f := ((hψ.pieces t).copies n).iso)
    (g := ((hφ.pieces (g t)).copies n).iso) ?_ _).symm.trans ?_)
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (spinMap_spinMap φ.isIsometric ψ.isIsometric t x)
  · exact (congrArg _ (Fock.Iso.map_symm_map _ _)).trans (Fock.Iso.map_symm_map _ _)

theorem Map.IsFibrewise.fock_flip (h : B.flip.IsFibrewise) (s : S.space) (v : B.Fock n s) :
    h.fock n s v = Fock.Pieces.parity _ v := by
  refine Fock.Iso.symm_map_eq ((Fock.Iso.map_eq_parity ?_ _).trans (Fock.Space.parity_parity v))
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (spinMap_flip B.flip.isIsometric s x)

end Map

section Gluing

variable {Y₀ Y₁ Y₂ Y₃ : LineObject S} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
  {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- The product of the Fock spaces that belongs to gluing. -/
def IsGluing.fock (h : IsGluing g₁ g₂) (s : S.space) :
    B₂.Fock n s →ₗ[ℝ] B₁.Fock n s →ₗ[ℝ] B.Fock n s :=
  ((h.pieces s).copies n).glue

theorem IsGluing.parity_fock (h : IsGluing g₁ g₂) (s : S.space) (v : B₂.Fock n s)
    (w : B₁.Fock n s) : Fock.Pieces.parity _ (h.fock n s v w) =
      h.fock n s (Fock.Pieces.parity _ v) (Fock.Pieces.parity _ w) :=
  ((h.pieces s).copies n).parity_glue v w

theorem IsGluing.eventually_fock_transport (h : IsGluing g₁ g₂) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ (v : B₂.Fock n s) (w : B₁.Fock n s),
      h.fock n t (B₂.transport n s t v) (B₁.transport n s t w) =
        B.transport n s t (h.fock n s v w) := by
  filter_upwards [B.eventually_exists_isTransport s, B₁.eventually_exists_isTransport s,
    B₂.eventually_exists_isTransport s, eventually_isNear_spinMap h.1.2 B₂.isFibrewiseConnected
      B₂.isProperMap_core B.isFibrewiseConnected B.isProperMap_core s,
    eventually_isNear_spinMap h.1.1 B₁.isFibrewiseConnected B₁.isProperMap_core
      B.isFibrewiseConnected B.isProperMap_core s] with t ⟨φ, hφ⟩ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ k₂ k₁ v w
  rw [hφ.transport_eq n, hφ₁.transport_eq n, hφ₂.transport_eq n]
  refine (((h.pieces s).copies n).map_glue ((h.pieces t).copies n) (hφ₂.isIso.copies n)
    (hφ₁.isIso.copies n) (hφ.isIso.copies n) ?_ ?_ ?_ v w).symm
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((hφ.piece _ _).1 (k₂ _ _ ((hφ₂.piece _ _).2 rfl))).symm
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((hφ.piece _ _).1 (k₁ _ _ ((hφ₁.piece _ _).2 rfl))).symm
  · rintro ⟨i, q⟩
    exact congrArg (Sigma.mk i) ((hφ₂.source _ _).1 ((hφ₁.target _ _).2 rfl))

variable (B) in
theorem reflLeft_pieces (s : S.space) (x : B.family.SpinComponents B.core s) :
    spinMap B.isGluing_reflLeft.1.2 s x = x :=
  spinMap_id _ rfl s x

variable (B) in
theorem reflRight_pieces (s : S.space) (x : B.family.SpinComponents B.core s) :
    spinMap B.isGluing_reflRight.1.1 s x = x :=
  spinMap_id _ rfl s x

theorem IsGluing.existsUnique_fock (h : IsGluing g₁ g₂) (s : S.space) {W : Type*} [AddCommGroup W]
    [Module ℝ W] (b : B₂.Fock n s →ₗ[ℝ] B₁.Fock n s →ₗ[ℝ] W)
    (hb : ∀ x a y, b (B₂.isGluing_reflLeft.fock n s x a) y =
      b x (B₁.isGluing_reflRight.fock n s a y)) :
    ∃! L : B.Fock n s →ₗ[ℝ] W, ∀ x y, L (h.fock n s x y) = b x y := by
  refine ((h.pieces s).copies n).existsUnique_glue ((B₂.isGluing_reflLeft.pieces s).copies n)
    ((B₁.isGluing_reflRight.pieces s).copies n) ?_ ?_ b hb
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B₂.reflLeft_pieces s x)
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) (B₁.reflRight_pieces s x)

/-- The unit of the Fock space of an identity bordism. -/
def fockOne (Y : LineObject S) (s : S.space) : Y.refl.Fock n s :=
  Fock.Pieces.toSpace _ 1

theorem fock_one (s : S.space) (x : B.Fock n s) :
    B.isGluing_reflLeft.fock n s x (fockOne n Y₀ s) = x := by
  refine ((B.isGluing_reflLeft.pieces s).copies n).glue_one ?_ x
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (B.reflLeft_pieces s x)

theorem one_fock (s : S.space) (x : B.Fock n s) :
    B.isGluing_reflRight.fock n s (fockOne n Y₂ s) x = x := by
  refine ((B.isGluing_reflRight.pieces s).copies n).one_glue ?_ x
  rintro ⟨i, x⟩
  exact congrArg (Sigma.mk i) (B.reflRight_pieces s x)

theorem eventually_transport_one (Y : LineObject S) (s : S.space) :
    ∀ᶠ t in 𝓝 s, Y.refl.transport n s t (fockOne n Y s) = fockOne n Y t := by
  filter_upwards [Y.refl.eventually_exists_isTransport s] with t ⟨φ, hφ⟩
  rw [hφ.transport_eq n]
  exact Fock.Iso.map_one _

theorem Map.IsFibrewise.fock_one {Y' : LineObject S'} {Y : LineObject S} {φ : Map f Y'.refl Y.refl}
    (h : φ.IsFibrewise) (t : S'.space) : h.fock n t (fockOne n Y (f t)) = fockOne n Y' t :=
  Fock.Iso.map_one _

theorem IsGluing.fock_assoc {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
    {B₃ : LineBordism Y₂ Y₃} {B₁₂ : LineBordism Y₀ Y₂} {B₂₃ : LineBordism Y₁ Y₃}
    {B : LineBordism Y₀ Y₃} {a₁ : Germ B₁.core B₁₂.core} {a₂ : Germ B₂.core B₁₂.core}
    {b₁ : Germ B₁₂.core B.core} {b₂ : Germ B₃.core B.core} {c₁ : Germ B₂.core B₂₃.core}
    {c₂ : Germ B₃.core B₂₃.core} {d₁ : Germ B₁.core B.core} {d₂ : Germ B₂₃.core B.core}
    (a : IsGluing a₁ a₂) (b : IsGluing b₁ b₂) (c : IsGluing c₁ c₂) (d : IsGluing d₁ d₂)
    (e₁ : b₁.comp a₁ = d₁) (e₂ : b₁.comp a₂ = d₂.comp c₁) (e₃ : b₂ = d₂.comp c₂) (s : S.space)
    (x : B₁.Fock n s) (y : B₂.Fock n s) (z : B₃.Fock n s) :
    b.fock n s z (a.fock n s y x) = d.fock n s (c.fock n s z y) x := by
  refine ((a.pieces s).copies n).glue_assoc ((b.pieces s).copies n) ((c.pieces s).copies n)
    ((d.pieces s).copies n) ?_ ?_ ?_ x y z
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap b.1.1 a.1.1 s x).trans (spinMap_congr _ _ e₁ s x))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap b.1.1 a.1.2 s x).trans
      ((spinMap_congr _ _ e₂ s x).trans (spinMap_spinMap d.1.2 c.1.1 s x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_congr _ (d.1.2.comp c.1.2) e₃ s x).trans
      (spinMap_spinMap d.1.2 c.1.2 s x).symm)

/-- Isometries commute with gluing. -/
theorem IsGluing.fock_map {Y₀' Y₁' Y₂' : LineObject S'} {B₁' : LineBordism Y₀' Y₁'}
    {B₂' : LineBordism Y₁' Y₂'} {B' : LineBordism Y₀' Y₂'} {g₁' : Germ B₁'.core B'.core}
    {g₂' : Germ B₂'.core B'.core} (h' : IsGluing g₁' g₂') (h : IsGluing g₁ g₂) {φ₁ : Map f B₁' B₁}
    {φ₂ : Map f B₂' B₂} {φ : Map f B' B} (i₁ : φ₁.IsFibrewise) (i₂ : φ₂.IsFibrewise)
    (i : φ.IsFibrewise) (e₁ : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily)
    (e₂ : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) (t : S'.space) (x : B₂.Fock n (f t))
    (y : B₁.Fock n (f t)) :
    i.fock n t (h.fock n (f t) x y) = h'.fock n t (i₂.fock n t x) (i₁.fock n t y) := by
  refine Fock.Iso.symm_map_eq ((((h'.pieces t).copies n).map_glue ((h.pieces (f t)).copies n)
    ((i₂.pieces t).copies n) ((i₁.pieces t).copies n) ((i.pieces t).copies n) ?_ ?_ ?_ _ _).trans
      (congrArg₂ (fun x y => h.fock n (f t) x y) (Fock.Iso.map_symm_map _ x)
        (Fock.Iso.map_symm_map _ y)))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap h.1.2 φ₂.isIsometric t x).trans
      ((spinMap_congr _ _ e₂.symm t x).trans (spinMap_spinMap φ.isIsometric h'.1.2 t x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap h.1.1 φ₁.isIsometric t x).trans
      ((spinMap_congr _ _ e₁.symm t x).trans (spinMap_spinMap φ.isIsometric h'.1.1 t x).symm))
  · rintro ⟨i, q⟩
    exact congrArg (Sigma.mk i) (h.onSource_eq h' e₁ e₂ t q)

end Gluing

section Union

variable {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {D : LineBordism W₀ W₁} {φ : Map (.id S) B D} {ψ : Map (.id S) C D}

/-- The product of the Fock spaces that belongs to a disjoint union. -/
def Map.IsUnion.fock (w : φ.IsUnion ψ) (s : S.space) :
    B.Fock n s →ₗ[ℝ] C.Fock n s →ₗ[ℝ] D.Fock n s :=
  ((w.pieces s).copies n).union

theorem Map.IsUnion.parity_fock (w : φ.IsUnion ψ) (s : S.space) (x : B.Fock n s) (y : C.Fock n s) :
    Fock.Pieces.parity _ (w.fock n s x y) =
      w.fock n s (Fock.Pieces.parity _ x) (Fock.Pieces.parity _ y) :=
  Fock.Iso.parity_union _ x y

theorem Map.IsUnion.bijective_fock (w : φ.IsUnion ψ) (s : S.space) :
    Function.Bijective (TensorProduct.lift (w.fock n s)) :=
  Fock.Iso.bijective_union _

theorem Map.IsUnion.eventually_fock_transport (w : φ.IsUnion ψ) (s : S.space) :
    ∀ᶠ t in 𝓝 s, ∀ (x : B.Fock n s) (y : C.Fock n s),
      w.fock n t (B.transport n s t x) (C.transport n s t y) =
        D.transport n s t (w.fock n s x y) := by
  filter_upwards [B.eventually_exists_isTransport s, C.eventually_exists_isTransport s,
    D.eventually_exists_isTransport s, eventually_isNear_spinMap φ.isIsometric
      B.isFibrewiseConnected B.isProperMap_core D.isFibrewiseConnected D.isProperMap_core s,
    eventually_isNear_spinMap ψ.isIsometric C.isFibrewiseConnected C.isProperMap_core
      D.isFibrewiseConnected D.isProperMap_core s] with t ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ k k' x y
  rw [hb.transport_eq n, hc.transport_eq n, hd.transport_eq n]
  refine (Fock.Iso.map_union ?_ ?_ x y).symm
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((hd.piece _ _).1 (k _ _ ((hb.piece _ _).2 rfl)))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((hd.piece _ _).1 (k' _ _ ((hc.piece _ _).2 rfl)))

theorem Map.IsUnion.fock_comm (w : φ.IsUnion ψ) (w' : ψ.IsUnion φ) (s : S.space) {x : B.Fock n s}
    {y : C.Fock n s} {p q : ℕ} (hx : Fock.Pieces.parity _ x = (-1 : ℤ) ^ p • x)
    (hy : Fock.Pieces.parity _ y = (-1 : ℤ) ^ q • y) :
    w.fock n s x y = (-1 : ℤ) ^ (p * q) • w'.fock n s y x :=
  Fock.Iso.union_comm (fun _ => rfl) (fun _ => rfl) hx hy

theorem Map.IsUnion.fock_assoc {A₁ C₁ A₂ C₂ A₃ C₃ A₁₂ C₁₂ A₂₃ C₂₃ A C : LineObject S}
    {B₁ : LineBordism A₁ C₁} {B₂ : LineBordism A₂ C₂} {B₃ : LineBordism A₃ C₃}
    {B₁₂ : LineBordism A₁₂ C₁₂} {B₂₃ : LineBordism A₂₃ C₂₃} {B : LineBordism A C}
    {a₁ : Map (.id S) B₁ B₁₂} {a₂ : Map (.id S) B₂ B₁₂} {b₁ : Map (.id S) B₁₂ B}
    {b₂ : Map (.id S) B₃ B} {c₁ : Map (.id S) B₂ B₂₃} {c₂ : Map (.id S) B₃ B₂₃}
    {d₁ : Map (.id S) B₁ B} {d₂ : Map (.id S) B₂₃ B} (a : a₁.IsUnion a₂) (b : b₁.IsUnion b₂)
    (c : c₁.IsUnion c₂) (d : d₁.IsUnion d₂) (e₁ : b₁.comp a₁ = d₁) (e₂ : b₁.comp a₂ = d₂.comp c₁)
    (e₃ : b₂ = d₂.comp c₂) (s : S.space) (x : B₁.Fock n s) (y : B₂.Fock n s) (z : B₃.Fock n s) :
    b.fock n s (a.fock n s x y) z = d.fock n s x (c.fock n s y z) := by
  refine Fock.Iso.union_assoc ?_ ?_ ?_ x y z
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap b₁.isIsometric a₁.isIsometric s x).trans
      (spinMap_congr _ _ (congrArg Map.onFamily e₁) s x))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap b₁.isIsometric a₂.isIsometric s x).trans
      ((spinMap_congr _ _ (congrArg Map.onFamily e₂) s x).trans
        (spinMap_spinMap d₂.isIsometric c₁.isIsometric s x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_congr _ (d₂.isIsometric.comp c₂.isIsometric)
      (congrArg Map.onFamily e₃) s x).trans
        (spinMap_spinMap d₂.isIsometric c₂.isIsometric s x).symm)

/-- Isometries commute with disjoint unions. -/
theorem Map.IsUnion.fock_map {Y₀' Y₁' Z₀' Z₁' W₀' W₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'}
    {C' : LineBordism Z₀' Z₁'} {D' : LineBordism W₀' W₁'} {φ' : Map (.id S') B' D'}
    {ψ' : Map (.id S') C' D'} (w' : φ'.IsUnion ψ') (w : φ.IsUnion ψ) {b : Map f B' B}
    {c : Map f C' C} {d : Map f D' D} (hb : b.IsFibrewise) (hc : c.IsFibrewise) (hd : d.IsFibrewise)
    (e₁ : d.comp φ' = φ.comp b) (e₂ : d.comp ψ' = ψ.comp c) (t : S'.space) (x : B.Fock n (f t))
    (y : C.Fock n (f t)) :
    hd.fock n t (w.fock n (f t) x y) = w'.fock n t (hb.fock n t x) (hc.fock n t y) := by
  refine Fock.Iso.symm_map_eq ((Fock.Iso.map_union (U := ((w'.pieces t).copies n).iso)
    (U' := ((w.pieces (f t)).copies n).iso) (e := ((hb.pieces t).copies n).iso)
    (f := ((hc.pieces t).copies n).iso) ?_ ?_ _ _).trans
      (congrArg₂ (fun x y => w.fock n (f t) x y) (Fock.Iso.map_symm_map _ x)
        (Fock.Iso.map_symm_map _ y)))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap d.isIsometric φ'.isIsometric t x).trans
      ((spinMap_congr _ _ (congrArg Map.onFamily e₁) t x).trans
        (spinMap_spinMap φ.isIsometric b.isIsometric t x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap d.isIsometric ψ'.isIsometric t x).trans
      ((spinMap_congr _ _ (congrArg Map.onFamily e₂) t x).trans
        (spinMap_spinMap ψ.isIsometric c.isIsometric t x).symm))

/-- Gluing commutes with disjoint unions. -/
theorem IsGluing.fock_union {A₀ A₁ A₂ C₀ C₁ C₂ D₀ D₁ D₂ : LineObject S} {B₁ : LineBordism A₀ A₁}
    {B₂ : LineBordism A₁ A₂} {B : LineBordism A₀ A₂} {C₁' : LineBordism C₀ C₁}
    {C₂' : LineBordism C₁ C₂} {C : LineBordism C₀ C₂} {D₁' : LineBordism D₀ D₁}
    {D₂' : LineBordism D₁ D₂} {D : LineBordism D₀ D₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} {h₁ : Germ C₁'.core C.core} {h₂ : Germ C₂'.core C.core}
    {k₁ : Germ D₁'.core D.core} {k₂ : Germ D₂'.core D.core} {a₁ : Map (.id S) B₁ D₁'}
    {b₁ : Map (.id S) C₁' D₁'} {a₂ : Map (.id S) B₂ D₂'} {b₂ : Map (.id S) C₂' D₂'}
    {a : Map (.id S) B D} {b : Map (.id S) C D} (g : IsGluing g₁ g₂) (h : IsGluing h₁ h₂)
    (k : IsGluing k₁ k₂) (w₁ : a₁.IsUnion b₁) (w₂ : a₂.IsUnion b₂) (w : a.IsUnion b)
    (e₁ : a.onFamily.comp g₁ = k₁.comp a₁.onFamily) (e₂ : a.onFamily.comp g₂ = k₂.comp a₂.onFamily)
    (e₃ : b.onFamily.comp h₁ = k₁.comp b₁.onFamily) (e₄ : b.onFamily.comp h₂ = k₂.comp b₂.onFamily)
    (s : S.space) {x₁ : B₁.Fock n s} (y₁ : C₁'.Fock n s) (x₂ : B₂.Fock n s) {y₂ : C₂'.Fock n s}
    {p q : ℕ} (hx : Fock.Pieces.parity _ x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : Fock.Pieces.parity _ y₂ = (-1 : ℤ) ^ q • y₂) :
    k.fock n s (w₂.fock n s x₂ y₂) (w₁.fock n s x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • w.fock n s (g.fock n s x₂ x₁) (h.fock n s y₂ y₁) := by
  rw [mul_comm p q]
  refine ((g.pieces s).copies n).glue_union ((h.pieces s).copies n) ((k.pieces s).copies n)
    ((w₂.pieces s).copies n) ((w₁.pieces s).copies n) ((w.pieces s).copies n) ?_ ?_ ?_ ?_ ?_ ?_
    x₂ y₁ hy hx
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap k.1.2 a₂.isIsometric s x).trans
      ((spinMap_congr _ _ e₂.symm s x).trans (spinMap_spinMap a.isIsometric g.1.2 s x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap k.1.1 a₁.isIsometric s x).trans
      ((spinMap_congr _ _ e₁.symm s x).trans (spinMap_spinMap a.isIsometric g.1.1 s x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap k.1.2 b₂.isIsometric s x).trans
      ((spinMap_congr _ _ e₄.symm s x).trans (spinMap_spinMap b.isIsometric h.1.2 s x).symm))
  · rintro ⟨i, x⟩
    exact congrArg (Sigma.mk i) ((spinMap_spinMap k.1.1 b₁.isIsometric s x).trans
      ((spinMap_congr _ _ e₃.symm s x).trans (spinMap_spinMap b.isIsometric h.1.1 s x).symm))
  · rintro ⟨i, q⟩
    exact congrArg (Sigma.mk i) (k.onSource_eq g e₁ e₂ s q)
  · rintro ⟨i, q⟩
    exact congrArg (Sigma.mk i) (k.onSource_eq h e₃ e₄ s q)

theorem existsUnique_smul_fockOne {Y : LineObject S} (hY : IsEmpty Y.core.space) (s : S.space)
    (v : Y.refl.Fock n s) : ∃! c : ℝ, c • fockOne n Y s = v := by
  have : IsEmpty ((Y.refl.pieces s).copies n).pieces.Piece := by
    refine ⟨?_⟩
    rintro ⟨i, x⟩
    obtain ⟨a, -, -⟩ := exists_fibreComponent_eq (x : Y.SpinComponents Y.refl.core s)
    obtain ⟨y, -⟩ := (core_refl Y).subset a.point.2
    exact hY.elim y
  exact Fock.Pieces.existsUnique_smul_one _ v

theorem Map.IsUnion.one_fock {Y : LineObject S} {a : Map (.id S) Y.refl D} (w : a.IsUnion φ)
    (h : φ.IsFibrewise) (s : S.space) (x : B.Fock n s) :
    h.fock n s (w.fock n s (fockOne n Y s) x) = x :=
  Fock.Iso.symm_map_eq (Fock.Iso.one_union (fun _ => rfl) x).symm

end Union

end Supermanifold.LineBordism

end
