import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace CanonModels.SpanSets

/-- A span `a ← X → b` of sets. -/
structure Span (a b : Type) : Type 1 where
  /-- The apex. -/
  X : Type
  /-- The leg to the source. -/
  s : X → a
  /-- The leg to the target. -/
  t : X → b

/-- A map of spans from `M : a ⇸ b` to `N : c ⇸ d` lying over `f : a → c` and `g : b → d`. -/
structure Sq {a b c d : Type} (M : Span a b) (N : Span c d) : Type 1 where
  /-- The left side. -/
  f : a → c
  /-- The right side. -/
  g : b → d
  /-- The map of apexes. -/
  k : M.X → N.X
  /-- Compatibility with the source legs. -/
  hs : ∀ x, N.s (k x) = f (M.s x)
  /-- Compatibility with the target legs. -/
  ht : ∀ x, N.t (k x) = g (M.t x)

/-- Two maps of spans are equal when their sides and apex maps are. -/
theorem Sq.ext' {a b c d : Type} {M : Span a b} {N : Span c d} {φ ψ : Sq M N} (hf : φ.f = ψ.f)
    (hg : φ.g = ψ.g) (hk : φ.k = ψ.k) : φ = ψ := by
  cases φ; cases ψ; cases hf; cases hg; cases hk; rfl

/-- The left side of a square, as a morphism of `Type`. -/
abbrev left {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N) : a ⟶ c :=
  TypeCat.ofHom φ.f

/-- The right side of a square, as a morphism of `Type`. -/
abbrev right {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N) : b ⟶ d :=
  TypeCat.ofHom φ.g

/-- The identity map of a span. -/
def vid {a b : Type} (M : Span a b) : Sq M M := ⟨id, id, id, fun _ => rfl, fun _ => rfl⟩

/-- Vertical composition: composition of maps of spans. -/
def vcomp {a b c d e f : Type} {M : Span a b} {N : Span c d} {P : Span e f} (φ : Sq M N)
    (ψ : Sq N P) : Sq M P :=
  ⟨ψ.f ∘ φ.f, ψ.g ∘ φ.g, ψ.k ∘ φ.k, fun x => by simp [ψ.hs, φ.hs],
    fun x => by simp [ψ.ht, φ.ht]⟩

/-- The identity span `a ← a → a`. -/
def hId (a : Type) : Span a a := ⟨a, id, id⟩

/-- The map of identity spans induced by a function. -/
def hIdSq {a b : Type} (f : a ⟶ b) : Sq (hId a) (hId b) :=
  ⟨f, f, f, fun _ => rfl, fun _ => rfl⟩

/-- Composition of spans by pullback: `M ⊙ N`, first `N`, then `M`. -/
def hComp {a b c : Type} (M : Span b c) (N : Span a b) : Span a c :=
  ⟨{p : N.X × M.X // N.t p.1 = M.s p.2}, fun p => N.s p.1.1, fun p => M.t p.1.2⟩

/-- Horizontal composition of maps of spans over a shared vertical side. -/
def hCompSq {a b c a' b' c' : Type} {M : Span b c} {M' : Span b' c'} {N : Span a b}
    {N' : Span a' b'} (φ : Sq M M') (ψ : Sq N N') (h : left φ = right ψ) :
    Sq (hComp M N) (hComp M' N') :=
  ⟨ψ.f, φ.g, fun p => ⟨(ψ.k p.1.1, φ.k p.1.2), by
      have h' : φ.f = ψ.g := congrArg (fun m => (ConcreteCategory.hom m : b → b')) h
      rw [ψ.ht, φ.hs, p.2, h']⟩,
    fun p => ψ.hs p.1.1, fun p => φ.ht p.1.2⟩

/-- The associator `(M ⊙ N) ⊙ P ⟶ M ⊙ (N ⊙ P)`: `(z, (y, x)) ↦ ((z, y), x)` for `x : M.X`,
`y : N.X`, `z : P.X`. -/
def hAssoc {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    Sq (hComp (hComp M N) P) (hComp M (hComp N P)) :=
  ⟨id, id, fun q => ⟨(⟨(q.1.1, q.1.2.1.1), q.2⟩, q.1.2.1.2), q.1.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The inverse associator `M ⊙ (N ⊙ P) ⟶ (M ⊙ N) ⊙ P`. -/
def hAssocInv {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    Sq (hComp M (hComp N P)) (hComp (hComp M N) P) :=
  ⟨id, id, fun q => ⟨(q.1.1.1.1, ⟨(q.1.1.1.2, q.1.2), q.2⟩), q.1.1.2⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- The left unitor `U_b ⊙ M ⟶ M`. -/
def hLeftUnitor {a b : Type} (M : Span a b) : Sq (hComp (hId b) M) M :=
  ⟨id, id, fun p => p.1.1, fun _ => rfl, fun p => p.2⟩

/-- The inverse left unitor `M ⟶ U_b ⊙ M`. -/
def hLeftUnitorInv {a b : Type} (M : Span a b) : Sq M (hComp (hId b) M) :=
  ⟨id, id, fun x => ⟨(x, M.t x), rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- The right unitor `M ⊙ U_a ⟶ M`. -/
def hRightUnitor {a b : Type} (M : Span a b) : Sq (hComp M (hId a)) M :=
  ⟨id, id, fun p => p.1.2, fun p => p.2.symm, fun _ => rfl⟩

/-- The inverse right unitor `M ⟶ M ⊙ U_a`. -/
def hRightUnitorInv {a b : Type} (M : Span a b) : Sq M (hComp M (hId a)) :=
  ⟨id, id, fun x => ⟨(M.s x, x), rfl⟩, fun _ => rfl, fun _ => rfl⟩

/-- The left side of the identity map of a span is the identity. -/
theorem left_vid {a b : Type} (M : Span a b) : left (vid M) = 𝟙 a := rfl
/-- The right side of the identity map of a span is the identity. -/
theorem right_vid {a b : Type} (M : Span a b) : right (vid M) = 𝟙 b := rfl
/-- The left side of a composite of maps of spans is the composite of the left sides. -/
theorem left_vcomp {a b c d e f : Type} {M : Span a b} {N : Span c d} {P : Span e f}
    (φ : Sq M N) (ψ : Sq N P) : left (vcomp φ ψ) = left φ ≫ left ψ := rfl
/-- The right side of a composite of maps of spans is the composite of the right sides. -/
theorem right_vcomp {a b c d e f : Type} {M : Span a b} {N : Span c d} {P : Span e f}
    (φ : Sq M N) (ψ : Sq N P) : right (vcomp φ ψ) = right φ ≫ right ψ := rfl
/-- The identity map of a span is a left unit for composition. -/
theorem vid_vcomp {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N) :
    vcomp (vid M) φ = φ := rfl
/-- The identity map of a span is a right unit for composition. -/
theorem vcomp_vid {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N) :
    vcomp φ (vid N) = φ := rfl
/-- Composition of maps of spans is associative. -/
theorem vcomp_assoc {a b c d e f g h : Type} {M : Span a b} {N : Span c d} {P : Span e f}
    {Q : Span g h} (φ : Sq M N) (ψ : Sq N P) (χ : Sq P Q) :
    vcomp (vcomp φ ψ) χ = vcomp φ (vcomp ψ χ) := rfl
/-- The left side of the map of identity spans induced by `f` is `f`. -/
theorem left_hIdSq {a b : Type} (f : a ⟶ b) : left (hIdSq f) = f := rfl
/-- The right side of the map of identity spans induced by `f` is `f`. -/
theorem right_hIdSq {a b : Type} (f : a ⟶ b) : right (hIdSq f) = f := rfl
/-- The identity function induces the identity map of the identity span. -/
theorem hIdSq_id (a : Type) : hIdSq (𝟙 a) = vid (hId a) := rfl
/-- A composite of functions induces the composite of the induced maps of identity spans. -/
theorem hIdSq_comp {a b c : Type} (f : a ⟶ b) (g : b ⟶ c) :
    hIdSq (f ≫ g) = vcomp (hIdSq f) (hIdSq g) := rfl
/-- The left side of a horizontal composite of maps of spans is the left side of the first. -/
theorem left_hCompSq {a b c a' b' c' : Type} {M : Span b c} {M' : Span b' c'} {N : Span a b}
    {N' : Span a' b'} (φ : Sq M M') (ψ : Sq N N') (h : left φ = right ψ) :
    left (hCompSq φ ψ h) = left ψ := rfl
/-- The right side of a horizontal composite of maps of spans is the right side of the second. -/
theorem right_hCompSq {a b c a' b' c' : Type} {M : Span b c} {M' : Span b' c'} {N : Span a b}
    {N' : Span a' b'} (φ : Sq M M') (ψ : Sq N N') (h : left φ = right ψ) :
    right (hCompSq φ ψ h) = right φ := rfl
/-- The horizontal composite of two identity maps of spans is the identity map. -/
theorem hCompSq_vid {a b c : Type} (M : Span b c) (N : Span a b) (h) :
    hCompSq (vid M) (vid N) h = vid (hComp M N) := rfl
/-- Interchange: horizontal composition of maps of spans respects their composition. -/
theorem hCompSq_vcomp {a b c a' b' c' a'' b'' c'' : Type} {M : Span b c} {M' : Span b' c'}
    {M'' : Span b'' c''} {N : Span a b} {N' : Span a' b'} {N'' : Span a'' b''} (φ : Sq M M')
    (φ' : Sq M' M'') (ψ : Sq N N') (ψ' : Sq N' N'') (h : left φ = right ψ)
    (h' : left φ' = right ψ') (h'') : vcomp (hCompSq φ ψ h) (hCompSq φ' ψ' h') =
      hCompSq (vcomp φ φ') (vcomp ψ ψ') h'' := rfl
/-- The left side of the associator is the identity. -/
theorem left_hAssoc {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    left (hAssoc M N P) = 𝟙 a := rfl
/-- The right side of the associator is the identity. -/
theorem right_hAssoc {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    right (hAssoc M N P) = 𝟙 d := rfl
/-- The left side of the inverse associator is the identity. -/
theorem left_hAssocInv {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    left (hAssocInv M N P) = 𝟙 a := rfl
/-- The right side of the inverse associator is the identity. -/
theorem right_hAssocInv {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    right (hAssocInv M N P) = 𝟙 d := rfl
/-- The associator followed by its inverse is the identity map. -/
theorem hAssoc_hAssocInv {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    vcomp (hAssoc M N P) (hAssocInv M N P) = vid _ := rfl
/-- The inverse associator followed by the associator is the identity map. -/
theorem hAssocInv_hAssoc {a b c d : Type} (M : Span c d) (N : Span b c) (P : Span a b) :
    vcomp (hAssocInv M N P) (hAssoc M N P) = vid _ := rfl
/-- The associator is natural in its three spans. -/
theorem hAssoc_naturality {a b c d a' b' c' d' : Type} {M : Span c d} {M' : Span c' d'}
    {N : Span b c} {N' : Span b' c'} {P : Span a b} {P' : Span a' b'} (φ : Sq M M')
    (ψ : Sq N N') (χ : Sq P P') (h₁ : left φ = right ψ) (h₂ : left ψ = right χ) (h₃) (h₄) :
    vcomp (hCompSq (hCompSq φ ψ h₁) χ h₃) (hAssoc M' N' P') =
      vcomp (hAssoc M N P) (hCompSq φ (hCompSq ψ χ h₂) h₄) := rfl
/-- The left side of the left unitor is the identity. -/
theorem left_hLeftUnitor {a b : Type} (M : Span a b) : left (hLeftUnitor M) = 𝟙 a := rfl
/-- The right side of the left unitor is the identity. -/
theorem right_hLeftUnitor {a b : Type} (M : Span a b) : right (hLeftUnitor M) = 𝟙 b := rfl
/-- The left side of the inverse left unitor is the identity. -/
theorem left_hLeftUnitorInv {a b : Type} (M : Span a b) : left (hLeftUnitorInv M) = 𝟙 a := rfl
/-- The right side of the inverse left unitor is the identity. -/
theorem right_hLeftUnitorInv {a b : Type} (M : Span a b) :
    right (hLeftUnitorInv M) = 𝟙 b := rfl
/-- The left unitor followed by its inverse is the identity map; this uses the pullback
equation. -/
theorem hLeftUnitor_hLeftUnitorInv {a b : Type} (M : Span a b) :
    vcomp (hLeftUnitor M) (hLeftUnitorInv M) = vid _ :=
  Sq.ext' rfl rfl (funext fun p => Subtype.ext (Prod.ext rfl p.2))
/-- The inverse left unitor followed by the left unitor is the identity map. -/
theorem hLeftUnitorInv_hLeftUnitor {a b : Type} (M : Span a b) :
    vcomp (hLeftUnitorInv M) (hLeftUnitor M) = vid M := rfl
/-- The left unitor is natural in its span. -/
theorem hLeftUnitor_naturality {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N) (h) :
    vcomp (hCompSq (hIdSq (right φ)) φ h) (hLeftUnitor N) = vcomp (hLeftUnitor M) φ := rfl
/-- The left side of the right unitor is the identity. -/
theorem left_hRightUnitor {a b : Type} (M : Span a b) : left (hRightUnitor M) = 𝟙 a := rfl
/-- The right side of the right unitor is the identity. -/
theorem right_hRightUnitor {a b : Type} (M : Span a b) : right (hRightUnitor M) = 𝟙 b := rfl
/-- The left side of the inverse right unitor is the identity. -/
theorem left_hRightUnitorInv {a b : Type} (M : Span a b) :
    left (hRightUnitorInv M) = 𝟙 a := rfl
/-- The right side of the inverse right unitor is the identity. -/
theorem right_hRightUnitorInv {a b : Type} (M : Span a b) :
    right (hRightUnitorInv M) = 𝟙 b := rfl
/-- The right unitor followed by its inverse is the identity map; this uses the pullback
equation. -/
theorem hRightUnitor_hRightUnitorInv {a b : Type} (M : Span a b) :
    vcomp (hRightUnitor M) (hRightUnitorInv M) = vid _ :=
  Sq.ext' rfl rfl (funext fun p => Subtype.ext (Prod.ext p.2.symm rfl))
/-- The inverse right unitor followed by the right unitor is the identity map. -/
theorem hRightUnitorInv_hRightUnitor {a b : Type} (M : Span a b) :
    vcomp (hRightUnitorInv M) (hRightUnitor M) = vid M := rfl
/-- The right unitor is natural in its span. -/
theorem hRightUnitor_naturality {a b c d : Type} {M : Span a b} {N : Span c d} (φ : Sq M N)
    (h) : vcomp (hCompSq φ (hIdSq (left φ)) h) (hRightUnitor N) = vcomp (hRightUnitor M) φ := rfl
/-- The pentagon law for the inverse associators of spans. -/
theorem pentagon {a b c d e : Type} (M : Span d e) (N : Span c d) (P : Span b c)
    (Q : Span a b) (h₁) (h₂) :
    vcomp (hCompSq (vid M) (hAssocInv N P Q) h₁)
      (vcomp (hAssocInv M (hComp N P) Q) (hCompSq (hAssocInv M N P) (vid Q) h₂)) =
      vcomp (hAssocInv M N (hComp P Q)) (hAssocInv (hComp M N) P Q) := rfl
/-- The triangle law relating the inverse associator and the unitors of spans. -/
theorem triangle {a b c : Type} (M : Span b c) (N : Span a b) (h₁) (h₂) :
    vcomp (hAssocInv M (hId b) N) (hCompSq (hRightUnitor M) (vid N) h₁) =
      hCompSq (vid M) (hLeftUnitor N) h₂ := rfl

end CanonModels.SpanSets
