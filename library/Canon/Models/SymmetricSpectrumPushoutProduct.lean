import Canon.AlgebraicTopology.Spectrum.Symmetric.Injective
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence

universe u

noncomputable section

namespace Canon.Models.SymmetricSpectrumPushoutProduct

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.SymmetricSpectrum (Hom HalfSmashHom iterStructureMap)

/-- The basepoint of `Xₙ` in simplicial degree `k`. -/
def pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : (X.X n).obj k :=
  (X.base n).app k PUnit.unit

/-- The `k`-simplex of `L` of a vertex `v : ∗ → L`. -/
def vert {L : SSet.{u}} (v : 𝟙_ SSet.{u} ⟶ L) (k : SimplexCategoryᵒᵖ) : L.obj k :=
  v.app k PUnit.unit

variable {X Y B Z : SSet.SymmetricSpectrum.{u}} {K L : SSet.{u}}

/-- A simplex of a product of simplicial sets from its two components. -/
def pair {A A' : SSet.{u}} {k : SimplexCategoryᵒᵖ} (a : A.obj k) (b : A'.obj k) :
    (A ⊗ A').obj k :=
  (a, b)

/-- Simplicial operators fix the basepoint. -/
theorem pt_map (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') : (X.X n).map θ (pt X n k) = pt X n k' :=
  (NatTrans.naturality_apply (X.base n) θ PUnit.unit).symm

/-- Simplicial operators fix a vertex. -/
theorem vert_map (v : 𝟙_ SSet.{u} ⟶ L) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    L.map θ (vert v k) = vert v k' :=
  (NatTrans.naturality_apply v θ PUnit.unit).symm

/-- Maps of spectra preserve basepoints. -/
theorem hom_pt (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    (Hom.app f n).app k (pt X n k) = pt Y n k :=
  types_congr_hom (NatTrans.congr_app (Hom.base f n) k) PUnit.unit

/-- Maps of spectra commute with simplicial operators. -/
theorem hom_map (f : X ⟶ Y) (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (X.X n).obj k) :
    (Hom.app f n).app k' ((X.X n).map θ x) = (Y.X n).map θ ((Hom.app f n).app k x) :=
  NatTrans.naturality_apply (Hom.app f n) θ x

/-- Maps of spectra are equivariant. -/
theorem hom_act (f : X ⟶ Y) (n : ℕ) (γ : Equiv.Perm (Fin n)) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) :
    (Hom.app f n).app k ((X.act n γ).hom.app k x) =
      (Y.act n γ).hom.app k ((Hom.app f n).app k x) :=
  types_congr_hom (NatTrans.congr_app (Hom.act f n γ) k) x

/-- Maps of spectra commute with the structure maps. -/
theorem hom_σ (f : X ⟶ Y) (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    (Hom.app f (n + 1)).app k ((X.σ n).app k (x, s)) =
      (Y.σ n).app k ((Hom.app f n).app k x, s) :=
  types_congr_hom (NatTrans.congr_app (Hom.σ f n) k) (x, s)

/-- The `Σₙ`-action fixes the basepoint. -/
theorem act_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) : (X.act n γ).hom.app k (pt X n k) = pt X n k :=
  types_congr_hom (NatTrans.congr_app (X.act_base n γ) k) PUnit.unit

/-- The structure map sends the basepoint to the basepoint. -/
theorem σ_pt (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (s : (Δ[1] : SSet.{u}).obj k) : (X.σ n).app k (pt X n k, s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_base n) k) (PUnit.unit, s)

/-- The structure map kills `Xₙ × ∂Δ[1]`. -/
theorem σ_boundary (X : SSet.SymmetricSpectrum.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (X.X n).obj k) (s : (∂Δ[1] : SSet.{u}).obj k) :
    (X.σ n).app k (x, (∂Δ[1]).ι.app k s) = pt X (n + 1) k :=
  types_congr_hom (NatTrans.congr_app (X.σ_boundary n) k) (x, s)

/-- Half-smash maps commute with simplicial operators. -/
theorem hs_map (H : HalfSmashHom X K Z) (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k')
    (x : (X.X n).obj k) (κ : K.obj k) :
    (H.app n).app k' ((X.X n).map θ x, K.map θ κ) = (Z.X n).map θ ((H.app n).app k (x, κ)) :=
  NatTrans.naturality_apply (H.app n) θ (pair (A := X.X n) (A' := K) x κ)

/-- Half-smash maps kill `∗ × K`. -/
theorem hs_pt (H : HalfSmashHom X K Z) (n : ℕ) (k : SimplexCategoryᵒᵖ) (κ : K.obj k) :
    (H.app n).app k (pt X n k, κ) = pt Z n k :=
  types_congr_hom (NatTrans.congr_app (H.base n) k) (PUnit.unit, κ)

/-- Half-smash maps are equivariant. -/
theorem hs_act (H : HalfSmashHom X K Z) (n : ℕ) (γ : Equiv.Perm (Fin n))
    (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k) (κ : K.obj k) :
    (H.app n).app k ((X.act n γ).hom.app k x, κ) =
      (Z.act n γ).hom.app k ((H.app n).app k (x, κ)) :=
  types_congr_hom (NatTrans.congr_app (H.act n γ) k) (x, κ)

/-- Half-smash maps commute with the structure maps. -/
theorem hs_σ (H : HalfSmashHom X K Z) (n : ℕ) (k : SimplexCategoryᵒᵖ) (x : (X.X n).obj k)
    (κ : K.obj k) (s : (Δ[1] : SSet.{u}).obj k) :
    (Z.σ n).app k ((H.app n).app k (x, κ), s) =
      (H.app (n + 1)).app k ((X.σ n).app k (x, s), κ) :=
  types_congr_hom (NatTrans.congr_app (H.σ n) k) ((x, κ), s)

/-- Maps out of the trivial spectrum are unique. -/
theorem trivial_hom_ext (a b : SSet.SymmetricSpectrum.trivial.{u} ⟶ Z) : a = b :=
  Hom.ext (funext fun n => ((Category.id_comp _).symm.trans (Hom.base a n)).trans
    ((Hom.base b n).symm.trans (Category.id_comp _)))

/-- `H ∘ (X ∧ i₊) : X ∧ K₊ → Z`, the restriction of `H : X ∧ L₊ → Z` along `i`. -/
def restrict (i : K ⟶ L) (H : HalfSmashHom X L Z) : HalfSmashHom X K Z where
  app n := (X.X n ◁ i) ≫ H.app n
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    hs_pt H n k (i.app k p.2))
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    hs_act H n γ k p.1 (i.app k p.2))
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    hs_σ H n k p.1.1 (i.app k p.1.2) p.2)

/-- `H (−, v) : X → Z`, a half-smash map `H : X ∧ L₊ → Z` at a vertex `v` of `L`. -/
def atVertex (H : HalfSmashHom X L Z) (v : 𝟙_ SSet.{u} ⟶ L) : X ⟶ Z where
  app n := { app k := ↾fun x => (H.app n).app k (x, vert v k)
             naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => by
               change (H.app n).app _ ((X.X n).map θ x, vert v _) = _
               rw [← vert_map v θ, hs_map]; rfl }
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => hs_pt H n k _)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
    hs_act H n γ k x _)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    (hs_σ H n k p.1 (vert v k) p.2).symm)

section Glue

variable (X B) (i : K ⟶ L) [Mono i] (φ : HalfSmashHom X K B)

/-- The components of a monomorphism `i` are injective. -/
theorem inj (k : SimplexCategoryᵒᵖ) : Function.Injective (i.app k) :=
  (mono_iff_injective (i.app k)).1 inferInstance

/-- The `k`-simplices of level `n` of the glueing: those of `Bₙ`, and the pairs `(x, l)` with
`x ≠ ∗` and `l` off the image of `i`. -/
def Cell (n : ℕ) (k : SimplexCategoryᵒᵖ) : Type u :=
  (B.X n).obj k ⊕
    {p : (X.X n).obj k × L.obj k // p.1 ≠ pt X n k ∧ ¬ ∃ κ, i.app k κ = p.2}

variable {X B}

open Classical in
/-- The normal form of `(x, l) ∈ Xₙ × L`: `φ (x, κ)` if `l = i κ`, the basepoint if `x = ∗`,
else the pair itself. -/
def mk {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (l : L.obj k) : Cell X B i n k :=
  if h : ∃ κ, i.app k κ = l then .inl ((φ.app n).app k (x, h.choose))
  else if hx : x = pt X n k then .inl (pt B n k) else .inr ⟨(x, l), hx, h⟩

variable {i} in
/-- A function out of `Cell` from one on `Bₙ` and one on `Xₙ × L`. -/
def desc {n : ℕ} {k : SimplexCategoryᵒᵖ} {W : Type*} (g : (B.X n).obj k → W)
    (s : (X.X n).obj k → L.obj k → W) : Cell X B i n k → W :=
  Sum.elim g fun p => s p.1.1 p.1.2

omit [Mono i] in
/-- A pair off the identifications is its own normal form. -/
theorem mk_inr {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (p : {p : (X.X n).obj k × L.obj k // p.1 ≠ pt X n k ∧ ¬ ∃ κ, i.app k κ = p.2}) :
    mk i φ p.1.1 p.1.2 = .inr p := by
  obtain ⟨⟨x, l⟩, hx, hl⟩ := p
  exact (dif_neg hl).trans (dif_neg hx)

/-- The pair `(x, i κ)` is `φ (x, κ)`. -/
theorem mk_i {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (κ : K.obj k) :
    mk i φ x (i.app k κ) = .inl ((φ.app n).app k (x, κ)) := by
  have h : ∃ κ', i.app k κ' = i.app k κ := ⟨κ, rfl⟩
  exact (dif_pos h).trans (congrArg (fun κ' => Sum.inl ((φ.app n).app k (x, κ')))
    (inj i k h.choose_spec))

/-- The pair `(∗, l)` is the basepoint. -/
theorem mk_pt {n : ℕ} {k : SimplexCategoryᵒᵖ} (l : L.obj k) :
    mk i φ (pt X n k) l = .inl (pt B n k) := by
  by_cases h : ∃ κ, i.app k κ = l
  · obtain ⟨κ, rfl⟩ := h
    rw [mk_i, hs_pt]
  · exact (dif_neg h).trans (dif_pos rfl)

/-- `desc` on a normal form, when the two pieces agree on the identifications. -/
theorem desc_mk {n : ℕ} {k : SimplexCategoryᵒᵖ} {W : Type*} (g : (B.X n).obj k → W)
    (s : (X.X n).obj k → L.obj k → W)
    (h₀ : ∀ x κ, s x (i.app k κ) = g ((φ.app n).app k (x, κ)))
    (h₁ : ∀ l, s (pt X n k) l = g (pt B n k))
    (x : (X.X n).obj k) (l : L.obj k) : desc g s (mk i φ x l) = s x l := by
  by_cases hl : ∃ κ, i.app k κ = l
  · obtain ⟨κ, rfl⟩ := hl
    rw [mk_i]; exact (h₀ x κ).symm
  by_cases hx : x = pt X n k
  · subst hx; rw [mk_pt]; exact (h₁ l).symm
  exact (congrArg (desc g s) (mk_inr i φ ⟨(x, l), hx, hl⟩)).trans rfl

/-- The simplicial operators of the glueing. -/
def cellMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    Cell X B i n k → Cell X B i n k' :=
  desc (fun b => .inl ((B.X n).map θ b)) (fun x l => mk i φ ((X.X n).map θ x) (L.map θ l))

/-- Simplicial operators act on normal forms coordinatewise. -/
theorem cellMap_mk (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (x : (X.X n).obj k)
    (l : L.obj k) : cellMap i φ n θ (mk i φ x l) = mk i φ ((X.X n).map θ x) (L.map θ l) :=
  desc_mk i φ _ _ (fun x κ => by rw [← NatTrans.naturality_apply i θ κ, mk_i, hs_map])
    (fun l => by rw [pt_map, mk_pt, pt_map]) x l

/-- The identity operator acts trivially on the glueing. -/
theorem cellMap_id (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cell X B i n k) :
    cellMap i φ n (𝟙 k) c = c := by
  rcases c with b | p
  · exact congrArg Sum.inl (Functor.map_id_apply (B.X n) k b)
  · rw [← mk_inr i φ p, cellMap_mk, Functor.map_id_apply, Functor.map_id_apply]

/-- The simplicial operators of the glueing compose. -/
theorem cellMap_comp (n : ℕ) {k k' k'' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (θ' : k' ⟶ k'')
    (c : Cell X B i n k) : cellMap i φ n (θ ≫ θ') c = cellMap i φ n θ' (cellMap i φ n θ c) := by
  rcases c with b | p
  · exact congrArg Sum.inl (Functor.map_comp_apply (B.X n) θ θ' b)
  · rw [← mk_inr i φ p, cellMap_mk, cellMap_mk, cellMap_mk, Functor.map_comp_apply,
      Functor.map_comp_apply]

/-- Level `n` of the glueing. -/
def level (n : ℕ) : SSet.{u} where
  obj k := Cell X B i n k
  map θ := ↾(cellMap i φ n θ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun c => cellMap_id i φ n c
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun c => cellMap_comp i φ n θ θ' c

/-- `γ ∈ Σₙ` acting on the glueing, through `Bₙ` and through `Xₙ`. -/
def actFun (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ} :
    Cell X B i n k → Cell X B i n k :=
  desc (fun b => .inl ((B.act n γ).hom.app k b)) (fun x l => mk i φ ((X.act n γ).hom.app k x) l)

/-- The action on normal forms. -/
theorem actFun_mk (n : ℕ) (γ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (x : (X.X n).obj k) (l : L.obj k) :
    actFun i φ n γ (mk i φ x l) = mk i φ ((X.act n γ).hom.app k x) l :=
  desc_mk i φ _ _ (fun x κ => by rw [mk_i, hs_act]) (fun l => by rw [act_pt, mk_pt, act_pt]) x l

/-- The action commutes with simplicial operators. -/
theorem actFun_cellMap (n : ℕ) (γ : Equiv.Perm (Fin n)) {k k' : SimplexCategoryᵒᵖ}
    (θ : k ⟶ k') (c : Cell X B i n k) :
    actFun i φ n γ (cellMap i φ n θ c) = cellMap i φ n θ (actFun i φ n γ c) := by
  rcases c with b | p
  · exact congrArg Sum.inl (NatTrans.naturality_apply (B.act n γ).hom θ b)
  · rw [← mk_inr i φ p, cellMap_mk, actFun_mk, actFun_mk, cellMap_mk, NatTrans.naturality_apply]

/-- The action on the glueing is a left action. -/
theorem actFun_mul (n : ℕ) (γ δ : Equiv.Perm (Fin n)) {k : SimplexCategoryᵒᵖ}
    (c : Cell X B i n k) : actFun i φ n γ (actFun i φ n δ c) = actFun i φ n (γ * δ) c := by
  have e : (X.act n (γ * δ)).hom = (X.act n δ).hom ≫ (X.act n γ).hom := by
    rw [map_mul]; rfl
  have e' : (B.act n (γ * δ)).hom = (B.act n δ).hom ≫ (B.act n γ).hom := by
    rw [map_mul]; rfl
  rcases c with b | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) b).symm
  · rw [← mk_inr i φ p, actFun_mk, actFun_mk, actFun_mk]
    exact congrArg (mk i φ · _) (types_congr_hom (NatTrans.congr_app e k) _).symm

/-- The identity permutation acts trivially on the glueing. -/
theorem actFun_one (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cell X B i n k) :
    actFun i φ n 1 c = c := by
  have e : (X.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  have e' : (B.act n 1).hom = 𝟙 _ := by rw [map_one]; rfl
  rcases c with b | p
  · exact congrArg Sum.inl (types_congr_hom (NatTrans.congr_app e' k) b)
  · rw [← mk_inr i φ p, actFun_mk]
    exact congrArg (mk i φ · _) (types_congr_hom (NatTrans.congr_app e k) _)

/-- The action of `γ` as a map of simplicial sets. -/
def actHom (n : ℕ) (γ : Equiv.Perm (Fin n)) : level i φ n ⟶ level i φ n where
  app _ := ↾(actFun i φ n γ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun c => actFun_cellMap i φ n γ θ c

/-- Composites of actions on the glueing. -/
theorem actHom_comp (n : ℕ) (γ δ : Equiv.Perm (Fin n)) :
    actHom i φ n δ ≫ actHom i φ n γ = actHom i φ n (γ * δ) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_mul i φ n γ δ c)

/-- The identity permutation acts as the identity map. -/
theorem actHom_one (n : ℕ) : actHom i φ n 1 = 𝟙 _ :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => actFun_one i φ n c)

/-- The `Σₙ`-action on level `n` by automorphisms. -/
def action (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level i φ n) where
  toFun γ := { hom := actHom i φ n γ, inv := actHom i φ n γ⁻¹
               hom_inv_id := by rw [actHom_comp, inv_mul_cancel, actHom_one]
               inv_hom_id := by rw [actHom_comp, mul_inv_cancel, actHom_one] }
  map_one' := Iso.ext (actHom_one i φ n)
  map_mul' γ δ := Iso.ext (actHom_comp i φ n γ δ).symm

/-- The structure map `σₙ` on the glueing, through `Bₙ` and through `Xₙ`. -/
def σFun (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cell X B i n k) (s : (Δ[1] : SSet.{u}).obj k) :
    Cell X B i (n + 1) k :=
  desc (fun b => .inl ((B.σ n).app k (b, s))) (fun x l => mk i φ ((X.σ n).app k (x, s)) l) c

/-- The structure map on normal forms. -/
theorem σFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (l : L.obj k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    σFun i φ n (mk i φ x l) s = mk i φ ((X.σ n).app k (x, s)) l :=
  desc_mk i φ _ _ (fun x κ => by rw [mk_i, hs_σ]) (fun l => by rw [σ_pt, mk_pt, σ_pt]) x l

/-- The structure map commutes with simplicial operators. -/
theorem σFun_cellMap (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') (c : Cell X B i n k)
    (s : (Δ[1] : SSet.{u}).obj k) :
    σFun i φ n (cellMap i φ n θ c) ((Δ[1] : SSet.{u}).map θ s) =
      cellMap i φ (n + 1) θ (σFun i φ n c s) := by
  rcases c with b | p
  · exact congrArg Sum.inl
      (NatTrans.naturality_apply (B.σ n) θ (pair (A := B.X n) (A' := Δ[1]) b s))
  · rw [← mk_inr i φ p, cellMap_mk, σFun_mk, σFun_mk, cellMap_mk]
    exact congrArg (mk i φ · _)
      (NatTrans.naturality_apply (X.σ n) θ (pair (A := X.X n) (A' := Δ[1]) p.1.1 s))

/-- The structure map kills level `n` times `∂Δ[1]`. -/
theorem σFun_boundary (n : ℕ) {k : SimplexCategoryᵒᵖ} (c : Cell X B i n k)
    (s : (∂Δ[1] : SSet.{u}).obj k) :
    σFun i φ n c ((∂Δ[1]).ι.app k s) = .inl (pt B (n + 1) k) := by
  rcases c with b | p
  · exact congrArg Sum.inl (σ_boundary B n k b s)
  · rw [← mk_inr i φ p, σFun_mk, σ_boundary, mk_pt]

/-- The structure map of the glueing as a map of simplicial sets. -/
def σHom (n : ℕ) : level i φ n ⊗ Δ[1] ⟶ level i φ (n + 1) where
  app _ := ↾fun p => σFun i φ n p.1 p.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p => σFun_cellMap i φ n θ p.1 p.2

/-- The iterated structure map on the `Bₙ` part is that of `B`. -/
theorem iter_inl (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ) :
    ∀ (b : (B.X n).obj k) v,
      iterStructureMap (σHom i φ) n k m (Sum.inl b) v =
        Sum.inl (iterStructureMap B.σ n k m b v) := by
  induction m with
  | zero => intro b v; rfl
  | succ m ih =>
    intro b v
    change σFun i φ (n + m) (iterStructureMap (σHom i φ) n k m (Sum.inl b) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    rfl

/-- The iterated structure map on normal forms is that of `X`. -/
theorem iter_mk (n : ℕ) (k : SimplexCategoryᵒᵖ) (l : L.obj k) (m : ℕ) :
    ∀ (x : (X.X n).obj k) v,
      iterStructureMap (σHom i φ) n k m (mk i φ x l) v =
        mk i φ (iterStructureMap X.σ n k m x v) l := by
  induction m with
  | zero => intro x v; rfl
  | succ m ih =>
    intro x v
    change σFun i φ (n + m) (iterStructureMap (σHom i φ) n k m (mk i φ x l) (Fin.init v))
      (v (Fin.last m)) = _
    rw [ih]
    exact σFun_mk i φ (n + m) _ l _

/-- The iterated structure maps of the glueing are equivariant. -/
theorem iter_equivariant (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (k : SimplexCategoryᵒᵖ) (c : Cell X B i n k) (v : Fin m → (Δ[1] : SSet.{u}).obj k) :
    iterStructureMap (σHom i φ) n k m (actFun i φ n γ c) (fun j => v (τ.symm j)) =
      actFun i φ (n + m) (Equiv.Perm.blockSum n m (γ, τ))
        (iterStructureMap (σHom i φ) n k m c v) := by
  rcases c with b | p
  · change iterStructureMap (σHom i φ) n k m (Sum.inl ((B.act n γ).hom.app k b)) _ = _
    rw [iter_inl, iter_inl, B.equivariant]
    rfl
  · rw [← mk_inr i φ p, actFun_mk, iter_mk, iter_mk, actFun_mk, X.equivariant]

/-- The glued spectrum `B ∪_{X ∧ K₊} X ∧ L₊`, based at the basepoint of `B`. -/
def glue : SSet.SymmetricSpectrum.{u} where
  X := level i φ
  base n := { app k := ↾fun _ => .inl (pt B n k)
              naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun _ =>
                congrArg Sum.inl (pt_map B n θ).symm }
  act := action i φ
  act_base n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg Sum.inl (act_pt B n γ k))
  σ := σHom i φ
  σ_base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p =>
    congrArg Sum.inl (σ_pt B n k p.2))
  σ_boundary n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_boundary i φ n p.1 p.2)
  equivariant n m γ τ k c v := iter_equivariant i φ n m γ τ k c v

/-- The inclusion `B → B ∪_{X ∧ K₊} X ∧ L₊`. -/
def inr : B ⟶ glue i φ where
  app n := { app k := ↾fun b => Sum.inl b }
  base _ := rfl
  act _ _ := rfl
  σ _ := rfl

/-- The map `X ∧ L₊ → B ∪_{X ∧ K₊} X ∧ L₊`, `(x, l) ↦ [x, l]`. -/
def sMap : HalfSmashHom X L (glue i φ) where
  app n := { app _ := ↾fun p => mk i φ p.1 p.2
             naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p =>
               (cellMap_mk i φ n θ p.1 p.2).symm }
  base n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    mk_pt i φ (n := n) p.2)
  act n γ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    (actFun_mk i φ n γ p.1 p.2).symm)
  σ n := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p =>
    σFun_mk i φ n p.1.1 p.1.2 p.2)

/-- The glueing square commutes, `[x, i κ] = φ (x, κ)`. -/
theorem sMap_w (n : ℕ) : (X.X n ◁ i) ≫ (sMap i φ).app n = φ.app n ≫ Hom.app (inr i φ) n :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => mk_i i φ p.1 p.2)

section descHom

variable {Z : SSet.SymmetricSpectrum.{u}} (g : B ⟶ Z) (s : HalfSmashHom X L Z)
  (h : ∀ n, (X.X n ◁ i) ≫ s.app n = φ.app n ≫ Hom.app g n)

/-- The level maps out of the glueing induced by `g` and `s`. -/
def descFun (n : ℕ) {k : SimplexCategoryᵒᵖ} : Cell X B i n k → (Z.X n).obj k :=
  desc (fun b => (Hom.app g n).app k b) (fun x l => (s.app n).app k (x, l))

include h in
/-- The induced map on normal forms is `s`. -/
theorem descFun_mk (n : ℕ) {k : SimplexCategoryᵒᵖ} (x : (X.X n).obj k) (l : L.obj k) :
    descFun i g s n (mk i φ x l) = (s.app n).app k (x, l) :=
  desc_mk i φ (fun b => (Hom.app g n).app k b) (fun x l => (s.app n).app k (x, l))
    (fun x κ => types_congr_hom (NatTrans.congr_app (h n) k) (x, κ))
    (fun l => (hs_pt s n k l).trans (hom_pt g n k).symm) x l

/-- The map out of the glueing induced by compatible `g : B → Z`, `s : X ∧ L₊ → Z`. -/
def descHom : glue i φ ⟶ Z where
  app n := { app k := ↾(descFun i g s n)
             naturality k k' θ := ConcreteCategory.hom_ext _ _ fun c => by
               rcases c with b | p
               · exact hom_map g n θ b
               · change descFun i g s n (cellMap i φ n θ (Sum.inr p)) =
                   (Z.X n).map θ (descFun i g s n (Sum.inr p))
                 rw [← mk_inr i φ p, cellMap_mk, descFun_mk i φ g s h, descFun_mk i φ g s h]
                 exact hs_map s n θ _ _ }
  base n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => hom_pt g n k)
  act n γ := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => by
    rcases c with b | p
    · exact hom_act g n γ k b
    · change descFun i g s n (actFun i φ n γ (Sum.inr p)) =
        (Z.act n γ).hom.app k (descFun i g s n (Sum.inr p))
      rw [← mk_inr i φ p, actFun_mk, descFun_mk i φ g s h, descFun_mk i φ g s h]
      exact hs_act s n γ k _ _)
  σ n := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun q => by
    obtain ⟨c, r⟩ := q
    rcases c with b | p
    · exact hom_σ g n k b r
    · change descFun i g s (n + 1) (σFun i φ n (Sum.inr p) r) =
        (Z.σ n).app k (descFun i g s n (Sum.inr p), r)
      rw [← mk_inr i φ p, σFun_mk, descFun_mk i φ g s h, descFun_mk i φ g s h]
      exact (hs_σ s n k _ _ r).symm)

/-- The induced map restricts to `g` on `B`. -/
theorem inr_descHom : inr i φ ≫ descHom i φ g s h = g := rfl

/-- The induced map restricts to `s` on `X ∧ L₊`. -/
theorem sMap_descHom : (sMap i φ).comp (descHom i φ g s h) = s :=
  HalfSmashHom.ext (funext fun n => NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun p => descFun_mk i φ g s h n p.1 p.2))

end descHom

/-- Maps out of the glueing are determined by their restrictions to `B` and `X ∧ L₊`. -/
theorem glue_hom_ext {Z : SSet.SymmetricSpectrum.{u}} {m m' : glue i φ ⟶ Z}
    (h₁ : inr i φ ≫ m = inr i φ ≫ m') (h₂ : (sMap i φ).comp m = (sMap i φ).comp m') : m = m' := by
  refine Hom.ext (funext fun n => NatTrans.ext (funext fun k =>
    ConcreteCategory.hom_ext _ _ fun c => ?_))
  rcases c with b | p
  · exact types_congr_hom (NatTrans.congr_app (congrArg (fun ψ => Hom.app ψ n) h₁) k) b
  · have e := types_congr_hom (NatTrans.congr_app
      (congrArg (fun H : HalfSmashHom X L Z => H.app n) h₂) k) p.1
    change (Hom.app m n).app k (Sum.inr p) = (Hom.app m' n).app k (Sum.inr p)
    rw [← mk_inr i φ p]
    exact e

end Glue

/-- The empty simplicial set. -/
def emptySSet : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- The map `∅ → L`. -/
def emptyTo (L : SSet.{u}) : emptySSet.{u} ⟶ L where
  app _ := ↾fun e => PEmpty.elim e
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun e => PEmpty.elim e

/-- The map `∅ → L` is a monomorphism. -/
scoped instance instMonoEmptyTo (L : SSet.{u}) : Mono (emptyTo L) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ =>
    (mono_iff_injective _).2 fun e => PEmpty.elim e

/-- The unique map `Y ∧ ∅₊ → ∗`. -/
def toTrivial (Y : SSet.SymmetricSpectrum.{u}) :
    HalfSmashHom Y emptySSet SSet.SymmetricSpectrum.trivial.{u} where
  app _ := toUnit _
  base _ := toUnit_unique _ _
  act _ _ := toUnit_unique _ _
  σ _ := toUnit_unique _ _

/-- The half-smash spectrum `Y ∧ L₊`: level `n` is `Yₙ ∧ L₊`, the pairs `(y, l)` with `y ≠ ∗`
together with the basepoint. -/
def halfSmash (Y : SSet.SymmetricSpectrum.{u}) (L : SSet.{u}) : SSet.SymmetricSpectrum.{u} :=
  glue (i := emptyTo L) (toTrivial Y)

/-- The quotient map `t : Y × L → Y ∧ L₊`. -/
def halfSmashι (Y : SSet.SymmetricSpectrum.{u}) (L : SSet.{u}) :
    HalfSmashHom Y L (halfSmash Y L) :=
  sMap (i := emptyTo L) (toTrivial Y)

/-- The compatibility over `∅` is vacuous. -/
theorem empty_compat (Y Z : SSet.SymmetricSpectrum.{u}) (L : SSet.{u})
    (s : HalfSmashHom Y L Z) (n : ℕ) :
    (Y.X n ◁ emptyTo L) ≫ s.app n =
      (toTrivial Y).app n ≫ Hom.app (SSet.SymmetricSpectrum.fromTrivial Z) n :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun p => PEmpty.elim p.2)

/-- The map `Y ∧ L₊ → Z` induced by a half-smash map `s : Y ∧ L₊ → Z`. -/
def halfSmashDesc {Y Z : SSet.SymmetricSpectrum.{u}} {L : SSet.{u}} (s : HalfSmashHom Y L Z) :
    halfSmash Y L ⟶ Z :=
  descHom (i := emptyTo L) (toTrivial Y) (SSet.SymmetricSpectrum.fromTrivial Z) s
    (empty_compat Y Z L s)

/-- The induced map restricts to `s`. -/
theorem halfSmashι_desc {Y Z : SSet.SymmetricSpectrum.{u}} {L : SSet.{u}}
    (s : HalfSmashHom Y L Z) : (halfSmashι Y L).comp (halfSmashDesc s) = s :=
  sMap_descHom _ _ _ _ _

/-- Maps out of `Y ∧ L₊` are determined on `Y × L`. -/
theorem halfSmash_hom_ext {Y Z : SSet.SymmetricSpectrum.{u}} {L : SSet.{u}}
    {m m' : halfSmash Y L ⟶ Z} (h : (halfSmashι Y L).comp m = (halfSmashι Y L).comp m') :
    m = m' :=
  glue_hom_ext (i := emptyTo L) (toTrivial Y) (trivial_hom_ext _ _) h

/-- The universal property of the half-smash: every `s : Y ∧ L₊ → Z` factors uniquely. -/
theorem halfSmash_univ (Y : SSet.SymmetricSpectrum.{u}) (L : SSet.{u})
    (Z : SSet.SymmetricSpectrum.{u}) (s : HalfSmashHom Y L Z) :
    ∃! m : halfSmash Y L ⟶ Z, (halfSmashι Y L).comp m = s :=
  ⟨halfSmashDesc s, halfSmashι_desc s, fun _ hm =>
    halfSmash_hom_ext (hm.trans (halfSmashι_desc s).symm)⟩

section PushoutProduct

variable (c : X ⟶ Y) (i : K ⟶ L) [Mono i]

/-- The source `Y ∧ K₊ ∪_{X ∧ K₊} X ∧ L₊` of the pushout-product `c □ i`. -/
def pushoutProductSource : SSet.SymmetricSpectrum.{u} :=
  glue (i := i) ((halfSmashι Y K).precomp c)

/-- The map `Y ∧ i₊ : Y ∧ K₊ → Y ∧ L₊`. -/
def halfSmashMap : halfSmash Y K ⟶ halfSmash Y L :=
  halfSmashDesc (restrict i (halfSmashι Y L))

omit [Mono i] in
/-- The map `Y ∧ i₊` sends `(y, κ)` to `(y, i κ)`. -/
theorem halfSmashι_comp_map :
    (halfSmashι Y K).comp (halfSmashMap (Y := Y) i) = restrict i (halfSmashι Y L) :=
  halfSmashι_desc _

omit [Mono i] in
/-- The square `X ∧ K₊ → Y ∧ K₊ → Y ∧ L₊ = X ∧ K₊ → X ∧ L₊ → Y ∧ L₊` commutes. -/
theorem pushoutProduct_compat (n : ℕ) :
    (X.X n ◁ i) ≫ ((halfSmashι Y L).precomp c).app n =
      ((halfSmashι Y K).precomp c).app n ≫ Hom.app (halfSmashMap (Y := Y) i) n := by
  have e := congrArg (fun H : HalfSmashHom Y K (halfSmash Y L) => H.app n)
    (halfSmashι_comp_map (Y := Y) i)
  change (halfSmashι Y K).app n ≫ Hom.app (halfSmashMap (Y := Y) i) n =
    (Y.X n ◁ i) ≫ (halfSmashι Y L).app n at e
  change (X.X n ◁ i) ≫ (Hom.app c n ▷ L) ≫ (halfSmashι Y L).app n =
    ((Hom.app c n ▷ K) ≫ (halfSmashι Y K).app n) ≫ Hom.app (halfSmashMap (Y := Y) i) n
  rw [Category.assoc, e, whisker_exchange_assoc]

/-- The pushout-product map `c □ i : Y ∧ K₊ ∪_{X ∧ K₊} X ∧ L₊ → Y ∧ L₊`. -/
def pushoutProductMap : pushoutProductSource c i ⟶ halfSmash Y L :=
  descHom (i := i) ((halfSmashι Y K).precomp c) (halfSmashMap i)
    ((halfSmashι Y L).precomp c) (pushoutProduct_compat c i)

/-- The leg `X ∧ L₊ → Y ∧ K₊ ∪_{X ∧ K₊} X ∧ L₊` of the pushout square. -/
def pushoutProductA : HalfSmashHom X L (pushoutProductSource c i) :=
  sMap (i := i) ((halfSmashι Y K).precomp c)

/-- The leg `Y ∧ K₊ → Y ∧ K₊ ∪_{X ∧ K₊} X ∧ L₊` of the pushout square. -/
def pushoutProductB : HalfSmashHom Y K (pushoutProductSource c i) :=
  (halfSmashι Y K).comp (inr (i := i) ((halfSmashι Y K).precomp c))

/-- The pushout square of `c □ i` commutes on `X ∧ K₊`. -/
theorem pushoutProduct_w (n : ℕ) :
    (X.X n ◁ i) ≫ (pushoutProductA c i).app n = (Hom.app c n ▷ K) ≫ (pushoutProductB c i).app n :=
  (sMap_w (i := i) ((halfSmashι Y K).precomp c) n).trans (Category.assoc _ _ _)

/-- The source of `c □ i` is the pushout: every commuting pair out of `X ∧ L₊`, `Y ∧ K₊`
factors uniquely. -/
theorem pushoutProduct_univ (Z : SSet.SymmetricSpectrum.{u}) (a' : HalfSmashHom X L Z)
    (b' : HalfSmashHom Y K Z)
    (h : ∀ n, (X.X n ◁ i) ≫ a'.app n = (Hom.app c n ▷ K) ≫ b'.app n) :
    ∃! m : pushoutProductSource c i ⟶ Z,
      (pushoutProductA c i).comp m = a' ∧ (pushoutProductB c i).comp m = b' := by
  obtain ⟨mB, hmB, hmB'⟩ := halfSmash_univ Y K Z b'
  have hc : ∀ n, (X.X n ◁ i) ≫ a'.app n =
      ((halfSmashι Y K).precomp c).app n ≫ Hom.app mB n := fun n => by
    have e := congrArg (fun H : HalfSmashHom Y K Z => H.app n) hmB
    change (halfSmashι Y K).app n ≫ Hom.app mB n = b'.app n at e
    change _ = ((Hom.app c n ▷ K) ≫ (halfSmashι Y K).app n) ≫ Hom.app mB n
    rw [Category.assoc, e]
    exact h n
  refine ⟨descHom (i := i) _ mB a' hc, ⟨sMap_descHom _ _ _ _ _, ?_⟩, fun m hm => ?_⟩
  · exact hmB
  · refine glue_hom_ext (i := i) _ ?_ (hm.1.trans (sMap_descHom _ _ _ _ _).symm)
    have e : (halfSmashι Y K).comp (inr i ((halfSmashι Y K).precomp c) ≫ m) = b' :=
      (HalfSmashHom.ext (funext fun _ => (Category.assoc _ _ _).symm)).trans hm.2
    exact (hmB' _ e).trans (inr_descHom (i := i) _ mB a' hc).symm

/-- `c □ i` restricts to `c ∧ L₊` on `X ∧ L₊`. -/
theorem pushoutProduct_fac_a (n : ℕ) :
    (pushoutProductA c i).app n ≫ Hom.app (pushoutProductMap c i) n =
      (Hom.app c n ▷ L) ≫ (halfSmashι Y L).app n :=
  congrArg (fun H : HalfSmashHom X L (halfSmash Y L) => H.app n)
    (sMap_descHom (i := i) _ _ _ (pushoutProduct_compat c i))

/-- `c □ i` restricts to `Y ∧ i₊` on `Y ∧ K₊`. -/
theorem pushoutProduct_fac_b (n : ℕ) :
    (pushoutProductB c i).app n ≫ Hom.app (pushoutProductMap c i) n =
      (Y.X n ◁ i) ≫ (halfSmashι Y L).app n :=
  (Category.assoc _ _ _).trans
    (congrArg (fun H : HalfSmashHom Y K (halfSmash Y L) => H.app n) (halfSmashι_comp_map i))

/-- `c □ i` on a simplex of `Y ∧ K₊` is `Y ∧ i₊`. -/
theorem pushoutProductMap_inl (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (b : ((halfSmash Y K).X n).obj k) :
    (Hom.app (pushoutProductMap c i) n).app k (Sum.inl b) =
      (Hom.app (halfSmashMap (Y := Y) i) n).app k b :=
  rfl

/-- `c □ i` on a pair `(x, l)` of the glued part is `[c x, l]`. -/
theorem pushoutProductMap_inr (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (p : {p : (X.X n).obj k × L.obj k // p.1 ≠ pt X n k ∧ ¬ ∃ κ, i.app k κ = p.2}) :
    (Hom.app (pushoutProductMap c i) n).app k (Sum.inr p) =
      ((halfSmashι Y L).app n).app k ((Hom.app c n).app k p.1.1, p.1.2) :=
  rfl

end PushoutProduct

/-- `Y ∧ i₊` sends the basepoint part to the basepoint. -/
theorem halfSmashMap_inl (i : K ⟶ L) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (t : (SSet.SymmetricSpectrum.trivial.{u}.X n).obj k) :
    (Hom.app (halfSmashMap (Y := Y) i) n).app k (Sum.inl t) = pt (halfSmash Y L) n k :=
  rfl

/-- `Y ∧ i₊` sends `(y, κ)` to `[y, i κ]`. -/
theorem halfSmashMap_inr (i : K ⟶ L) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (p : {p : (Y.X n).obj k × K.obj k //
      p.1 ≠ pt Y n k ∧ ¬ ∃ e, (emptyTo K).app k e = p.2}) :
    (Hom.app (halfSmashMap (Y := Y) i) n).app k (Sum.inr p) =
      ((halfSmashι Y L).app n).app k (p.1.1, i.app k p.1.2) :=
  rfl

/-- A pair `(y, l)` with `y` off the basepoint is its own simplex of `Y ∧ L₊`. -/
theorem halfSmashι_of_ne (n : ℕ) (k : SimplexCategoryᵒᵖ) (y : (Y.X n).obj k) (l : L.obj k)
    (hy : y ≠ pt Y n k) :
    ((halfSmashι Y L).app n).app k (y, l) =
      Sum.inr ⟨(y, l), hy, fun ⟨e, _⟩ => PEmpty.elim e⟩ :=
  mk_inr (emptyTo L) (toTrivial Y) ⟨(y, l), hy, fun ⟨e, _⟩ => PEmpty.elim e⟩

/-- A levelwise injective map of spectra sends only the basepoint to the basepoint. -/
theorem ne_pt_of_injective (c : X ⟶ Y) {n : ℕ} {k : SimplexCategoryᵒᵖ}
    (hc : Function.Injective ((Hom.app c n).app k)) {x : (X.X n).obj k} (hx : x ≠ pt X n k) :
    (Hom.app c n).app k x ≠ pt Y n k :=
  fun h => hx (hc (h.trans (hom_pt c n k).symm))

/-- Hovey–Shipley–Smith, Corollary 1.3.6, injectivity half: if `c` is a levelwise monomorphism
and `i` a monomorphism, then `c □ i` is a levelwise monomorphism. -/
theorem pushoutProductMap_injective (c : X ⟶ Y) (i : K ⟶ L) [Mono i]
    (hc : ∀ n k, Function.Injective ((Hom.app c n).app k)) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((Hom.app (pushoutProductMap c i) n).app k) := by
  have vB : ∀ (y : (Y.X n).obj k) (κ : K.obj k) (hy : y ≠ pt Y n k) hy',
      (Hom.app (pushoutProductMap c i) n).app k (Sum.inl (Sum.inr ⟨(y, κ), hy, hy'⟩)) =
        Sum.inr ⟨(y, i.app k κ), hy, fun ⟨e, _⟩ => PEmpty.elim e⟩ := fun y κ hy hy' =>
    halfSmashι_of_ne n k y (i.app k κ) hy
  have vC : ∀ (x : (X.X n).obj k) (l : L.obj k) (hx : x ≠ pt X n k) hl,
      (Hom.app (pushoutProductMap c i) n).app k (Sum.inr ⟨(x, l), hx, hl⟩) =
        Sum.inr ⟨((Hom.app c n).app k x, l), ne_pt_of_injective c (hc n k) hx,
          fun ⟨e, _⟩ => PEmpty.elim e⟩ := fun x l hx _ =>
    halfSmashι_of_ne n k _ l (ne_pt_of_injective c (hc n k) hx)
  rintro ((t | ⟨⟨y, κ⟩, hy, hy'⟩) | ⟨⟨x, l⟩, hx, hl⟩) ((t' | ⟨⟨y', κ'⟩, hy2, hy2'⟩) |
    ⟨⟨x', l'⟩, hx', hl'⟩) h
  · cases t; cases t'; rfl
  · rw [vB y' κ' hy2 hy2'] at h; cases h
  · rw [vC x' l' hx' hl'] at h; cases h
  · rw [vB y κ hy hy'] at h; cases h
  · rw [vB y κ hy hy', vB y' κ' hy2 hy2'] at h
    obtain ⟨rfl, e⟩ := Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))
    obtain rfl := inj i k e
    rfl
  · rw [vB y κ hy hy', vC x' l' hx' hl'] at h
    exact absurd ⟨κ, (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2⟩ hl'
  · rw [vC x l hx hl] at h; cases h
  · rw [vC x l hx hl, vB y' κ' hy2 hy2'] at h
    exact absurd ⟨κ', (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2.symm⟩ hl
  · rw [vC x l hx hl, vC x' l' hx' hl'] at h
    obtain ⟨e, rfl⟩ := Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))
    obtain rfl := hc n k e
    rfl

/-- `c □ i` misses `[y, l]` when `y ≠ ∗` is off the image of `c` and `l` off the image of `i`. -/
theorem pushoutProductMap_ne (c : X ⟶ Y) (i : K ⟶ L) [Mono i]
    (hc : ∀ n k, Function.Injective ((Hom.app c n).app k)) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (y : (Y.X n).obj k) (hy : y ≠ pt Y n k) (hyc : ∀ x, (Hom.app c n).app k x ≠ y)
    (l : L.obj k) (hl : ¬ ∃ κ, i.app k κ = l) (a : ((pushoutProductSource c i).X n).obj k) :
    (Hom.app (pushoutProductMap c i) n).app k a ≠ ((halfSmashι Y L).app n).app k (y, l) := by
  rw [halfSmashι_of_ne n k y l hy]
  rcases a with (t | ⟨⟨y', κ⟩, hy', hy''⟩) | ⟨⟨x, l'⟩, hx, hl'⟩
  · intro h; cases h
  · intro h
    exact hl ⟨κ, (Prod.mk.inj (congrArg Subtype.val
      (Sum.inr.inj ((halfSmashι_of_ne n k y' (i.app k κ) hy').symm.trans h)))).2⟩
  · rw [pushoutProductMap_inr, halfSmashι_of_ne n k _ l' (ne_pt_of_injective c (hc n k) hx)]
    intro h
    exact hyc x (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).1

/-- An isomorphism of symmetric spectra is surjective on the simplices of every level. -/
theorem surjective_of_isIso (f : X ⟶ Y) [IsIso f] (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Surjective ((Hom.app f n).app k) := fun y =>
  ⟨(Hom.app (inv f) n).app k y,
    congrArg (fun φ : Y ⟶ Y => (Hom.app φ n).app k y) (IsIso.inv_hom_id f)⟩

/-- The map `y ↦ [y, v]` of a vertex `v` is injective on every level. -/
theorem atVertex_halfSmashι_injective (v : 𝟙_ SSet.{u} ⟶ L) (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((Hom.app (atVertex (halfSmashι Y L) v) n).app k) := by
  intro x x' h
  change ((halfSmashι Y L).app n).app k (x, vert v k) =
    ((halfSmashι Y L).app n).app k (x', vert v k) at h
  by_cases hx : x = pt Y n k <;> by_cases hx' : x' = pt Y n k
  · rw [hx, hx']
  · rw [hx, hs_pt, halfSmashι_of_ne n k x' _ hx'] at h; cases h
  · rw [hx', hs_pt, halfSmashι_of_ne n k x _ hx] at h; cases h
  · rw [halfSmashι_of_ne n k x _ hx, halfSmashι_of_ne n k x' _ hx'] at h
    exact (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).1

/-- The vertex `1` of `Δ[1]`. -/
def vertexOne : 𝟙_ SSet.{u} ⟶ Δ[1] :=
  SSet.const (X := 𝟙_ SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 1)

/-- The cylinder inclusion `S ∧ i₁ : S → S ∧ Δ[1]₊` of the simplicial sphere spectrum at the
free end `1` of `Δ[1]`. -/
def sphereCylinderIncl :
    SSet.SymmetricSpectrum.sphereSpectrum.{0} ⟶
      halfSmash SSet.SymmetricSpectrum.sphereSpectrum Δ[1] :=
  atVertex (halfSmashι _ _) vertexOne

/-- The cylinder inclusion `S → S ∧ Δ[1]₊` is injective on every level. -/
theorem sphereCylinderIncl_injective (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((Hom.app sphereCylinderIncl n).app k) :=
  atVertex_halfSmashι_injective vertexOne n k

/-- Hovey–Shipley–Smith, Corollary 1.3.6, at the model: `(S ∧ i₁) □ (∂Δ[1] → Δ[1])` is injective
on every level. -/
theorem sphereCylinder_pushoutProductMap_injective (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective ((Hom.app (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) n).app k) :=
  pushoutProductMap_injective _ _ sphereCylinderIncl_injective n k

/-- The non-degenerate `1`-simplex `id : ⦋1⦌ → ⦋1⦌` of `Δ[1]`. -/
def edge : Δ[1] _⦋1⦌ := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)

/-- The edge of `Δ[1]` is not in its boundary. -/
theorem edge_not_mem_boundary : ¬ ∃ κ, (∂Δ[1]).ι.app (op ⦋1⦌) κ = edge := by
  rintro ⟨κ, hκ⟩
  have hmem := κ.2
  rw [SSet.mem_boundary_iff_notMem_range] at hmem
  obtain ⟨j, hj⟩ := hmem
  have e : (κ.1 : Δ[1] _⦋1⦌) = edge := hκ
  exact hj ⟨j, by rw [e]; rfl⟩

/-- The non-basepoint `1`-simplex of `S⁰`, level `0` of the sphere spectrum. -/
def sphereOne : (SSet.SymmetricSpectrum.sphereSpectrum.{0}.X 0).obj (op ⦋1⦌) :=
  (some ⟨Fin.elim0, fun j => j.elim0⟩ : Option (SSet.OpenCube 0 (op ⦋1⦌)))

/-- The simplex `[1, edge]` of `S ∧ Δ[1]₊` in level `0`, off the image of the cylinder inclusion
at the end `1`. -/
def cylinderEdge : ((halfSmash SSet.SymmetricSpectrum.sphereSpectrum Δ[1]).X 0).obj (op ⦋1⦌) :=
  ((halfSmashι _ _).app 0).app _ (sphereOne, edge)

/-- `1 ≠ ∗` in `S⁰`. -/
theorem sphereOne_ne_pt : sphereOne ≠ pt _ 0 (op ⦋1⦌) := fun h => by cases h

/-- `[1, edge]` is not the basepoint of `S ∧ Δ[1]₊`. -/
theorem cylinderEdge_ne_pt : cylinderEdge ≠ pt _ 0 (op ⦋1⦌) := by
  rw [cylinderEdge, halfSmashι_of_ne 0 _ _ _ sphereOne_ne_pt]
  intro h; cases h

/-- `[1, edge]` is off the image of the cylinder inclusion, whose simplices lie at the end `1`. -/
theorem sphereCylinderIncl_ne_cylinderEdge (x : _) :
    (Hom.app sphereCylinderIncl 0).app (op ⦋1⦌) x ≠ cylinderEdge := by
  change ((halfSmashι _ _).app 0).app _ (x, vert vertexOne _) ≠ cylinderEdge
  rw [cylinderEdge, halfSmashι_of_ne 0 _ _ _ sphereOne_ne_pt]
  by_cases hx : x = pt _ 0 (op ⦋1⦌)
  · rw [hx, hs_pt]; intro h; cases h
  · rw [halfSmashι_of_ne 0 _ _ _ hx]
    intro h
    have e : vert vertexOne (op ⦋1⦌) = edge :=
      (Prod.mk.inj (congrArg Subtype.val (Sum.inr.inj h))).2
    have h1 : (vert vertexOne (op ⦋1⦌)) 0 = 1 := rfl
    have h0 : edge 0 = 0 := rfl
    rw [e, h0] at h1
    exact absurd h1 (by decide)

/-- The simplex `[[1, edge], edge]` of level `0` of `(S ∧ Δ[1]₊) ∧ Δ[1]₊` is not hit by
`(S ∧ i₁) □ (∂Δ[1] → Δ[1])`. -/
theorem sphereCylinder_pushoutProductMap_ne
    (a : ((pushoutProductSource sphereCylinderIncl (∂Δ[1]).ι).X 0).obj (op ⦋1⦌)) :
    (Hom.app (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) 0).app _ a ≠
      ((halfSmashι _ Δ[1]).app 0).app _ (cylinderEdge, edge) :=
  pushoutProductMap_ne _ _ sphereCylinderIncl_injective 0 _ _ cylinderEdge_ne_pt
    sphereCylinderIncl_ne_cylinderEdge _ edge_not_mem_boundary a

/-- `(S ∧ i₁) □ (∂Δ[1] → Δ[1])` is not an isomorphism. -/
theorem sphereCylinder_pushoutProductMap_not_isIso :
    ¬ IsIso (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) := fun _ => by
  obtain ⟨a, ha⟩ := surjective_of_isIso (pushoutProductMap sphereCylinderIncl (∂Δ[1]).ι) 0
    (op ⦋1⦌) (((halfSmashι _ Δ[1]).app 0).app _ (cylinderEdge, edge))
  exact sphereCylinder_pushoutProductMap_ne a ha

end Canon.Models.SymmetricSpectrumPushoutProduct
