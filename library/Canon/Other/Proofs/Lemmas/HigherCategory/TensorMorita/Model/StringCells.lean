import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelStringExtend
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.StringExtension

/-!
# Strings of short length

A morphism of level diagrams is a string of length `1`, a pair with a chosen composite one of
length `2`, and four such triangles fitting together one of length `3`; their identity edges are
identities. Their restrictions are strings of the same kind, on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Lack,
*Icons*.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type} [Field k] {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q] [Preorder R]
  [Preorder R']

namespace LevelString

/-- The string of length `0`, with the identity as its edge. -/
def single {V : Fin 1 → LevelData k m P} : LevelString V where
  map {β γ} _ := Fin.cases (motive := fun β ↦ ∀ γ, LevelHom (V β) (V γ))
    (Fin.cases (LevelHom.id (V 0)) fun i ↦ i.elim0) (fun i ↦ i.elim0) β γ
  idIso := Fin.cases (Iso.refl _) fun i ↦ i.elim0
  compIso {β γ δ} _ _ := Fin.cases (motive := fun β ↦ ∀ γ δ : Fin 1,
      (Fin.cases (motive := fun β ↦ ∀ γ, LevelHom (V β) (V γ))
        (Fin.cases (LevelHom.id (V 0)) fun i ↦ i.elim0) (fun i ↦ i.elim0) β γ).comp
      (Fin.cases (motive := fun β ↦ ∀ γ, LevelHom (V β) (V γ))
        (Fin.cases (LevelHom.id (V 0)) fun i ↦ i.elim0) (fun i ↦ i.elim0) γ δ) ≅
      Fin.cases (motive := fun β ↦ ∀ γ, LevelHom (V β) (V γ))
        (Fin.cases (LevelHom.id (V 0)) fun i ↦ i.elim0) (fun i ↦ i.elim0) β δ)
    (Fin.cases (Fin.cases (LevelHom.idCompIso _) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (fun i ↦ i.elim0) β γ δ
  assoc {β γ δ ε} _ _ _ _ _ _ _ _ := by fin_cases β, γ, δ, ε; rfl
  id_comp {β γ} _ _ _ _ _ _ := by fin_cases β, γ; exact Category.comp_id _
  comp_id {β γ} _ _ _ _ _ _ := by fin_cases β, γ; exact Category.comp_id _

/-- Restriction takes the left unit comparison to the left unit comparison. -/
theorem idCompIso_pullback {L L' : LevelData k m P} (F : LevelHom L L') (φ : ColourMap m' m)
    (f : Q →o P) :
    HEq ((LevelHom.pullbackFunctor φ f).mapIso (LevelHom.idCompIso F))
      (LevelHom.idCompIso (F.pullback φ f)) :=
  heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun _ _ _ _ _ ↦ rfl))

/-- Restrictions of a string of length `0` are of length `0`. -/
theorem single_pullback {V : Fin 1 → LevelData k m P} (φ : ColourMap m' m) (f : Q →o P) :
    (single (V := V)).pullback φ f OrderHom.id = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ idCompIso_pullback _ φ f) fun i ↦ i.elim0)
      fun i ↦ i.elim0) fun i ↦ i.elim0)

/-- The constant string of length `0`. -/
theorem const_eq_single (L : LevelData k m P) : const (R := Fin 1) L = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
      fun i ↦ i.elim0)

/-- The first vertex of an extended string is a string of length `0`. -/
theorem cons_pullback_head {n : ℕ} {W : Fin (n + 2) → LevelData k m P}
    {x : LevelString fun β : Fin (n + 1) ↦ W β.succ}
    {G : ∀ β : Fin (n + 1), LevelHom (W 0) (W β.succ)}
    {e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ}
    (he : IsExtension x G e) (φ : ColourMap m' m) (f : Q →o P) :
    (cons e he).pullback φ f (OrderHom.const (Fin 1) (0 : Fin (n + 2))) = single :=
  eq_of_heq_components (Fin.cases (Fin.cases (fun _ ↦ rfl) fun i ↦ i.elim0) fun i ↦ i.elim0)
    (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (Fin.cases (fun _ _ ↦ idCompIso_pullback _ φ f) fun i ↦ i.elim0)
      fun i ↦ i.elim0) fun i ↦ i.elim0)

section Extended

variable {n : ℕ} {W : Fin (n + 2) → LevelData k m P}
  {x : LevelString fun β : Fin (n + 1) ↦ W β.succ}
  {G : ∀ β : Fin (n + 1), LevelHom (W 0) (W β.succ)}
  {e : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G β).comp (x.map h) ≅ G γ}

/-- An extended string restricts to the extended string of the restricted data. -/
theorem cons_pullback_eq (he : IsExtension x G e) (φ : ColourMap m' m) (f : Q →o P)
    {W' : Fin (n + 2) → LevelData k m' Q} (eW : ∀ β, (W β).pullback φ f = W' β)
    {x' : LevelString fun β : Fin (n + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n + 1), LevelHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'} (hx : HEq (x.pullback φ f OrderHom.id) x')
    (hG : ∀ β, HEq ((G β).pullback φ f) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq ((LevelHom.pullbackFunctor φ f).mapIso (e h)) (e' h)) :
    HEq ((cons e he).pullback φ f OrderHom.id) (cons e' he') :=
  (heq_of_eq (cons_pullback e he φ f)).trans (cons_heq _ eW hx hG w)

/-- A face keeping the first vertex of an extended string is the extended string of the faces. -/
theorem cons_pullback_succMap_heq {n' : ℕ} (g : Fin (n' + 1) →o Fin (n + 1))
    (he : IsExtension x G e) {W' : Fin (n' + 2) → LevelData k m P}
    (eW : ∀ β, W (succMap g β) = W' β) {x' : LevelString fun β : Fin (n' + 1) ↦ W' β.succ}
    {G' : ∀ β : Fin (n' + 1), LevelHom (W' 0) (W' β.succ)}
    {e' : ∀ {β γ : Fin (n' + 1)} (h : β ≤ γ), (G' β).comp (x'.map h) ≅ G' γ}
    {he' : IsExtension x' G' e'}
    (hx : HEq (x.pullback (ColourMap.id m) OrderHom.id g) x')
    (hG : ∀ β, HEq (G (g β)) (G' β))
    (w : ∀ β γ (h : β ≤ γ), HEq (e (g.monotone h)) (e' h)) :
    HEq ((cons e he).pullback (ColourMap.id m) OrderHom.id (succMap g)) (cons e' he') :=
  (cons_pullback_succMap_self e g he).trans (cons_heq _ eW hx hG w)

end Extended

/-- Restriction takes the right unit comparison to the right unit comparison. -/
theorem compIdIso_pullback {L L' : LevelData k m P} (F : LevelHom L L') (φ : ColourMap m' m)
    (f : Q →o P) :
    HEq ((LevelHom.pullbackFunctor φ f).mapIso (LevelHom.compIdIso F))
      (LevelHom.compIdIso (F.pullback φ f)) :=
  heq_of_eq (Iso.ext (LevelHom.hom_ext_cell fun _ _ _ _ _ ↦ rfl))

theorem compIdIso_id (L : LevelData k m P) :
    LevelHom.compIdIso (LevelHom.id L) = LevelHom.idCompIso (LevelHom.id L) :=
  Iso.ext (LevelHom.hom_ext_cell fun _ _ _ _ _ ↦ rfl)

section Hom

variable {W : Fin 2 → LevelData k m P}

/-- The edge from the first vertex of a string of length `1`. -/
def homEdges (F : LevelHom (W 0) (W 1)) : ∀ β : Fin 1, LevelHom (W 0) (W β.succ) :=
  Fin.cases F fun i ↦ i.elim0

/-- The comparison at the first vertex of a string of length `1`. -/
def homIso (F : LevelHom (W 0) (W 1)) : ∀ β γ : Fin 1, ∀ h : β ≤ γ,
    (homEdges F β).comp ((single (V := fun β : Fin 1 ↦ W β.succ)).map h) ≅ homEdges F γ :=
  Fin.cases (Fin.cases (fun _ ↦ LevelHom.compIdIso F) fun i ↦ i.elim0) fun i ↦ i.elim0

theorem isExtension_homIso (F : LevelHom (W 0) (W 1)) :
    IsExtension single (homEdges F) fun {β γ} h ↦ homIso F β γ h where
  comp_id β _ _ _ _ _ := by fin_cases β; exact Category.comp_id _
  assoc {β γ δ} _ _ _ _ _ _ _ := by fin_cases β, γ, δ; rfl

/-- The string of length `1` of a morphism. -/
def ofHom (F : LevelHom (W 0) (W 1)) : LevelString W :=
  cons _ (isExtension_homIso F)

/-- Morphisms of strings of length `1` from icons. -/
def ofHomMap {F F' : LevelHom (W 0) (W 1)} (η : F ⟶ F') : ofHom F ⟶ ofHom F' :=
  consHom (𝟙 single)
    (Fin.cases (motive := fun β ↦ homEdges F β ⟶ homEdges F' β) η fun i ↦ i.elim0)
    fun {β γ} _ ↦ by
      fin_cases β
      fin_cases γ
      exact (LevelHom.compIdIso_naturality η).symm

/-- Equal morphisms give equal strings of length `1`. -/
theorem heq_ofHom {W' : Fin 2 → LevelData k m P} (eW : W = W')
    {F : LevelHom (W 0) (W 1)} {F' : LevelHom (W' 0) (W' 1)} (h : HEq F F') :
    HEq (ofHom F) (ofHom F') := by
  subst eW
  rw [eq_of_heq h]

/-- Restriction in the first two variables commutes with strings of length `1`. -/
theorem ofHom_pullback (F : LevelHom (W 0) (W 1)) (φ : ColourMap m' m) (f : Q →o P) :
    (ofHom F).pullback φ f OrderHom.id =
      ofHom (W := fun β ↦ (W β).pullback φ f) (F.pullback φ f) :=
  eq_of_heq (cons_pullback_eq (isExtension_homIso F) φ f (fun _ ↦ rfl)
    (heq_of_eq (single_pullback φ f)) (Fin.cases HEq.rfl fun i ↦ i.elim0)
    (Fin.cases (Fin.cases (fun _ ↦ compIdIso_pullback F φ f) fun i ↦ i.elim0) fun i ↦ i.elim0))

/-- The constant string of length `1` is that of the identity. -/
theorem const_eq_ofHom (L : LevelData k m P) :
    const (R := Fin 2) L = ofHom (W := fun _ ↦ L) (LevelHom.id L) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_single L))
      (Fin.cases HEq.rfl fun i ↦ i.elim0)
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0)
        fun i ↦ i.elim0)))

end Hom

section Triangle

variable {W : Fin 3 → LevelData k m P} {F : LevelHom (W 0) (W 1)} {G : LevelHom (W 1) (W 2)}
  {H : LevelHom (W 0) (W 2)}

/-- The edges from the first vertex of a triangle. -/
def triangleEdges (F : LevelHom (W 0) (W 1)) (H : LevelHom (W 0) (W 2)) :
    ∀ β : Fin 2, LevelHom (W 0) (W β.succ) :=
  Fin.cases F (Fin.cases H fun i ↦ i.elim0)

/-- The comparisons at the first vertex of a triangle. -/
def triangleIso (τ : F.comp G ≅ H) : ∀ β γ : Fin 2, ∀ h : β ≤ γ,
    (triangleEdges F H β).comp ((ofHom (W := fun β : Fin 2 ↦ W β.succ) G).map h) ≅
      triangleEdges F H γ :=
  Fin.cases
    (Fin.cases (fun _ ↦ LevelHom.compIdIso F) (Fin.cases (fun _ ↦ τ) fun i ↦ i.elim0))
    (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
      (Fin.cases (fun _ ↦ LevelHom.compIdIso H) fun i ↦ i.elim0)) fun i ↦ i.elim0)

theorem isExtension_triangleIso (τ : F.comp G ≅ H) :
    IsExtension (ofHom (W := fun β : Fin 2 ↦ W β.succ) G) (triangleEdges F H)
      fun {β γ} h ↦ triangleIso τ β γ h where
  comp_id β _ _ _ _ _ := by fin_cases β <;> exact Category.comp_id _
  assoc {β γ δ} h h' S i j hij X := by
    fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans rfl
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The string of length `2` of a pair of morphisms with a composite. -/
def ofTriangle (τ : F.comp G ≅ H) : LevelString W :=
  cons _ (isExtension_triangleIso τ)

/-- Morphisms of strings of length `2` from three compatible icons. -/
def ofTriangleMap {F' : LevelHom (W 0) (W 1)} {G' : LevelHom (W 1) (W 2)}
    {H' : LevelHom (W 0) (W 2)} {τ : F.comp G ≅ H} {τ' : F'.comp G' ≅ H'} (η : F ⟶ F')
    (θ : G ⟶ G') (ζ : H ⟶ H') (w : τ.hom ≫ ζ = LevelHom.hcomp η θ ≫ τ'.hom) :
    ofTriangle τ ⟶ ofTriangle τ' :=
  consHom (ofHomMap θ)
    (Fin.cases (motive := fun β ↦ triangleEdges F H β ⟶ triangleEdges F' H' β) η
      (Fin.cases ζ fun i ↦ i.elim0))
    fun {β γ} h ↦ by
      fin_cases β <;> fin_cases γ
      · exact (LevelHom.compIdIso_naturality η).symm
      · exact w
      · exact absurd h (by decide)
      · exact (LevelHom.compIdIso_naturality ζ).symm

/-- Equal triangles give equal strings of length `2`. -/
theorem heq_ofTriangle {W' : Fin 3 → LevelData k m P} (eW : W = W')
    {F' : LevelHom (W' 0) (W' 1)} {G' : LevelHom (W' 1) (W' 2)} {H' : LevelHom (W' 0) (W' 2)}
    (hF : HEq F F') (hG : HEq G G') (hH : HEq H H') {τ : F.comp G ≅ H}
    {τ' : F'.comp G' ≅ H'} (hτ : HEq τ τ') : HEq (ofTriangle τ) (ofTriangle τ') := by
  subst eW
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hH
  rw [eq_of_heq hτ]

/-- Restriction in the first two variables commutes with strings of length `2`. -/
theorem ofTriangle_pullback (τ : F.comp G ≅ H) (φ : ColourMap m' m) (f : Q →o P) :
    (ofTriangle τ).pullback φ f OrderHom.id =
      ofTriangle (W := fun β ↦ (W β).pullback φ f) (F := F.pullback φ f) (G := G.pullback φ f)
        (H := H.pullback φ f) ((LevelHom.pullbackFunctor φ f).mapIso τ) := by
  refine eq_of_heq (cons_pullback_eq (isExtension_triangleIso τ) φ f (fun _ ↦ rfl) ?_ ?_ ?_)
  · exact heq_of_eq (ofHom_pullback (W := fun β : Fin 2 ↦ W β.succ) G φ f)
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases
      (Fin.cases (fun _ ↦ compIdIso_pullback F φ f) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ compIdIso_pullback H φ f) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The constant string of length `2` is that of the identities. -/
theorem const_eq_ofTriangle (L : LevelData k m P) :
    const (R := Fin 3) L =
      ofTriangle (W := fun _ ↦ L) (F := LevelHom.id L) (G := LevelHom.id L) (H := LevelHom.id L)
        (LevelHom.idCompIso (LevelHom.id L)) :=
  (const_eq_cons L).trans
    (eq_of_heq (cons_heq _ (fun _ ↦ rfl) (heq_of_eq (const_eq_ofHom L))
      (Fin.cases HEq.rfl (Fin.cases HEq.rfl fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm)
          (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
        (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
          (Fin.cases (fun _ ↦ heq_of_eq (compIdIso_id L).symm) fun i ↦ i.elim0))
          fun i ↦ i.elim0))))

/-- The face of a string of length `2` opposite to its first vertex. -/
theorem ofTriangle_pullback_succ (τ : F.comp G ≅ H) :
    (ofTriangle τ).pullback (ColourMap.id m) OrderHom.id (Fin.succOrderEmb 2).toOrderHom =
      ofHom (W := fun β : Fin 2 ↦ W β.succ) G :=
  cons_pullback_succ _ (isExtension_triangleIso τ)

/-- The face of a string of length `2` opposite to its last vertex. -/
theorem ofTriangle_pullback_front (τ : F.comp G ≅ H) :
    HEq ((ofTriangle τ).pullback (ColourMap.id m) OrderHom.id
        (succMap (OrderHom.const (Fin 1) (0 : Fin 2))))
      (ofHom (W := fun β ↦ W (succMap (OrderHom.const (Fin 1) (0 : Fin 2)) β)) F) := by
  refine cons_pullback_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (cons_pullback_head
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G) _ _)
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

/-- The face of a string of length `2` opposite to its middle vertex. -/
theorem ofTriangle_pullback_middle (τ : F.comp G ≅ H) :
    HEq ((ofTriangle τ).pullback (ColourMap.id m) OrderHom.id
        (succMap (Fin.succOrderEmb 1).toOrderHom))
      (ofHom (W := fun β ↦ W (succMap (Fin.succOrderEmb 1).toOrderHom β)) H) := by
  refine cons_pullback_succMap_heq _ (isExtension_triangleIso τ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (cons_pullback_succ _
      (isExtension_homIso (W := fun β : Fin 2 ↦ W β.succ) G))
  · exact Fin.cases HEq.rfl fun i ↦ i.elim0
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0) fun i ↦ i.elim0

end Triangle

section Tetrahedron

variable {W : Fin 4 → LevelData k m P} {F : LevelHom (W 0) (W 1)} {G : LevelHom (W 1) (W 2)}
  {K : LevelHom (W 2) (W 3)} {H : LevelHom (W 0) (W 2)} {J : LevelHom (W 1) (W 3)}
  {M : LevelHom (W 0) (W 3)}

/-- The edges from the first vertex of a tetrahedron. -/
def tetrahedronEdges (F : LevelHom (W 0) (W 1)) (H : LevelHom (W 0) (W 2))
    (M : LevelHom (W 0) (W 3)) : ∀ β : Fin 3, LevelHom (W 0) (W β.succ) :=
  Fin.cases F (Fin.cases H (Fin.cases M fun i ↦ i.elim0))

variable (τ₃ : F.comp G ≅ H) (τ₁ : H.comp K ≅ M) (τ₂ : F.comp J ≅ M) (τ₀ : G.comp K ≅ J)

/-- The comparisons at the first vertex of a tetrahedron. -/
def tetrahedronIso : ∀ β γ : Fin 3, ∀ h : β ≤ γ,
    (tetrahedronEdges F H M β).comp
        ((ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀).map h) ≅
      tetrahedronEdges F H M γ :=
  Fin.cases
    (Fin.cases (fun _ ↦ LevelHom.compIdIso F)
      (Fin.cases (fun _ ↦ τ₃) (Fin.cases (fun _ ↦ τ₂) fun i ↦ i.elim0)))
    (Fin.cases
      (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ LevelHom.compIdIso H) (Fin.cases (fun _ ↦ τ₁) fun i ↦ i.elim0)))
      (Fin.cases
        (Fin.cases (fun h ↦ absurd h (Fin.succ_pos _).not_ge)
          (Fin.cases (fun h ↦ absurd (Fin.succ_le_succ_iff.1 h) (Fin.succ_pos 0).not_ge)
            (Fin.cases (fun _ ↦ LevelHom.compIdIso M) fun i ↦ i.elim0)))
        fun i ↦ i.elim0))

/-- The condition that four triangles form a tetrahedron. -/
def IsTetrahedron : Prop :=
  ∀ (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : ((W 0).collage S).Cell i j h),
    ((K.hom S).app i j h).map (LevelHom.Icon.cellApp τ₃.hom S h X) ≫
        LevelHom.Icon.cellApp τ₁.hom S h X =
      LevelHom.Icon.cellApp τ₀.hom S h (((F.hom S).app i j h).obj X) ≫
        LevelHom.Icon.cellApp τ₂.hom S h X

variable {τ₃ τ₁ τ₂ τ₀}

theorem isExtension_tetrahedronIso (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    IsExtension (ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀) (tetrahedronEdges F H M)
      fun {β γ} h ↦ tetrahedronIso τ₃ τ₁ τ₂ τ₀ β γ h where
  comp_id β S i j h X := by
    fin_cases β <;> exact Category.comp_id _
  assoc {β γ δ} h h' S i j hij X := by
    fin_cases β <;> fin_cases γ <;> fin_cases δ <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact hτ S hij X
        | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans rfl
        | exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The string of length `3` of a tetrahedron. -/
def ofTetrahedron (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) : LevelString W :=
  cons _ (isExtension_tetrahedronIso hτ)

/-- Restrictions of tetrahedra are tetrahedra. -/
theorem IsTetrahedron.pullback (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) (φ : ColourMap m' m)
    (f : Q →o P) :
    IsTetrahedron (W := fun β ↦ (W β).pullback φ f) (F := F.pullback φ f) (G := G.pullback φ f)
      (K := K.pullback φ f) (H := H.pullback φ f) (J := J.pullback φ f) (M := M.pullback φ f)
      ((LevelHom.pullbackFunctor φ f).mapIso τ₃) ((LevelHom.pullbackFunctor φ f).mapIso τ₁)
      ((LevelHom.pullbackFunctor φ f).mapIso τ₂) ((LevelHom.pullbackFunctor φ f).mapIso τ₀) :=
  fun S _ _ h X ↦ hτ (φ.toFun S) (f.monotone h) X

/-- Restriction in the first two variables commutes with strings of length `3`. -/
theorem ofTetrahedron_pullback (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) (φ : ColourMap m' m)
    (f : Q →o P) :
    (ofTetrahedron hτ).pullback φ f OrderHom.id = ofTetrahedron (hτ.pullback φ f) := by
  refine eq_of_heq (cons_pullback_eq (isExtension_tetrahedronIso hτ) φ f (fun _ ↦ rfl) ?_ ?_ ?_)
  · exact heq_of_eq (ofTriangle_pullback (W := fun β : Fin 3 ↦ W β.succ) τ₀ φ f)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0)) <;> exact HEq.rfl
  · intro β γ h
    fin_cases β <;> fin_cases γ
    · exact compIdIso_pullback F φ f
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd h (by decide)
    · exact compIdIso_pullback H φ f
    · exact HEq.rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact compIdIso_pullback M φ f

/-- Equal tetrahedra give equal strings of length `3`. -/
theorem heq_ofTetrahedron {W' : Fin 4 → LevelData k m P} (eW : W = W')
    {F' : LevelHom (W' 0) (W' 1)} {G' : LevelHom (W' 1) (W' 2)} {K' : LevelHom (W' 2) (W' 3)}
    {H' : LevelHom (W' 0) (W' 2)} {J' : LevelHom (W' 1) (W' 3)} {M' : LevelHom (W' 0) (W' 3)}
    (hF : HEq F F') (hG : HEq G G') (hK : HEq K K') (hH : HEq H H') (hJ : HEq J J')
    (hM : HEq M M') {σ₃ : F'.comp G' ≅ H'} {σ₁ : H'.comp K' ≅ M'} {σ₂ : F'.comp J' ≅ M'}
    {σ₀ : G'.comp K' ≅ J'} (h₃ : HEq τ₃ σ₃) (h₁ : HEq τ₁ σ₁) (h₂ : HEq τ₂ σ₂) (h₀ : HEq τ₀ σ₀)
    (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) (hσ : IsTetrahedron σ₃ σ₁ σ₂ σ₀) :
    HEq (ofTetrahedron hτ) (ofTetrahedron hσ) := by
  subst eW
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  obtain rfl := eq_of_heq hK
  obtain rfl := eq_of_heq hH
  obtain rfl := eq_of_heq hJ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₀
  rfl

/-- The face of a string of length `3` opposite to its first vertex. -/
theorem ofTetrahedron_pullback_succ (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    (ofTetrahedron hτ).pullback (ColourMap.id m) OrderHom.id (Fin.succOrderEmb 3).toOrderHom =
      ofTriangle (W := fun β : Fin 3 ↦ W β.succ) τ₀ :=
  cons_pullback_succ _ (isExtension_tetrahedronIso hτ)

/-- The face of a string of length `3` opposite to its second vertex. -/
theorem ofTetrahedron_pullback_one (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((ofTetrahedron hτ).pullback (ColourMap.id m) OrderHom.id
        (succMap ((Fin.succOrderEmb 2).toOrderHom)))
      (ofTriangle (W := fun β ↦ W (succMap ((Fin.succOrderEmb 2).toOrderHom) β))
        (F := H) (G := K) (H := M) τ₁) := by
  refine cons_pullback_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact heq_of_eq (ofTriangle_pullback_succ (W := fun β : Fin 3 ↦ W β.succ) τ₀)
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The face of a string of length `3` opposite to its third vertex. -/
theorem ofTetrahedron_pullback_two (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((ofTetrahedron hτ).pullback (ColourMap.id m) OrderHom.id
        (succMap (succMap (Fin.succOrderEmb 1).toOrderHom)))
      (ofTriangle (W := fun β ↦ W (succMap (succMap (Fin.succOrderEmb 1).toOrderHom) β))
        (F := F) (G := J) (H := M) τ₂) := by
  refine cons_pullback_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact ofTriangle_pullback_middle (W := fun β : Fin 3 ↦ W β.succ) τ₀
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

/-- The face of a string of length `3` opposite to its last vertex. -/
theorem ofTetrahedron_pullback_front (hτ : IsTetrahedron τ₃ τ₁ τ₂ τ₀) :
    HEq ((ofTetrahedron hτ).pullback (ColourMap.id m) OrderHom.id
        (succMap (succMap (OrderHom.const (Fin 1) (0 : Fin 2)))))
      (ofTriangle (W := fun β ↦ W (succMap (succMap (OrderHom.const (Fin 1) (0 : Fin 2))) β))
        (F := F) (G := G) (H := H) τ₃) := by
  refine cons_pullback_succMap_heq _ (isExtension_tetrahedronIso hτ) (fun _ ↦ rfl) ?_ ?_ ?_
  · exact ofTriangle_pullback_front (W := fun β : Fin 3 ↦ W β.succ) τ₀
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) <;> exact HEq.rfl
  · exact Fin.cases (Fin.cases (fun _ ↦ HEq.rfl) (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0))
      (Fin.cases (Fin.cases (fun h ↦ absurd h (Fin.succ_pos 0).not_ge)
        (Fin.cases (fun _ ↦ HEq.rfl) fun i ↦ i.elim0)) fun i ↦ i.elim0)

end Tetrahedron

theorem isTetrahedron_id (L : LevelData k m P) :
    IsTetrahedron (W := fun _ : Fin 4 ↦ L) (F := LevelHom.id L) (G := LevelHom.id L)
      (K := LevelHom.id L) (H := LevelHom.id L) (J := LevelHom.id L) (M := LevelHom.id L)
      (LevelHom.idCompIso _) (LevelHom.idCompIso _) (LevelHom.idCompIso _)
      (LevelHom.idCompIso _) :=
  fun _ _ _ _ _ ↦ rfl

/-- The constant string of length `3` is that of the identities. -/
theorem const_eq_ofTetrahedron (L : LevelData k m P) :
    const (R := Fin 4) L = ofTetrahedron (isTetrahedron_id L) := by
  refine (const_eq_cons L).trans ?_
  refine eq_of_heq (cons_heq _ (fun _ ↦ rfl) ?_ ?_ ?_)
  · exact heq_of_eq (const_eq_ofTriangle L)
  · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0)) <;> exact HEq.rfl
  · intro β γ h
    fin_cases β <;> fin_cases γ
    · exact heq_of_eq (compIdIso_id L).symm
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd h (by decide)
    · exact heq_of_eq (compIdIso_id L).symm
    · exact HEq.rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact heq_of_eq (compIdIso_id L).symm

end LevelString

end Canon

end
