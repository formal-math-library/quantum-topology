import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CoincidingPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.EvaluatedDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues

/-!
# The functions of a degree at constant tuples of points

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`.  At the tuple `(x, .., x)` of `m` points of a curve, the functions of degree
`m` on local systems are the functions on `W'` of weight `c ^ m`, at the value of the local system
at `x`.  The permutations of the tuple act trivially on them, and their arrow to the functions on
local systems with values in `W'` is the evaluation at `x`.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.FunctionDegrees.exists_constantTuple`: the functions at a constant tuple.
* `MainEquivalence.FunctionDegrees.map_atPoint_move`: the permutations.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry InfinityCat FurtherNotions

noncomputable section

namespace MainEquivalence

section Functors

variable {A A' B B' C C' P P' E E' : Type*} [Category* A] [Category* A'] [Category* B]
  [Category* B'] [Category* C] [Category* C'] [Category* P] [Category* P'] [Category* E]
  [Category* E'] {F : A ⥤ A'} {F₁ : B ⥤ B'} {F₂ : C ⥤ C'} {F₃ : P ⥤ P'} {F₄ : E ⥤ E'} {s : A ⥤ B}
  {s' : A' ⥤ B'} {r : B ⥤ C} {r' : B' ⥤ C'} {q : A ⥤ P} {q' : A' ⥤ P'} {a : P ⥤ C} {a' : P' ⥤ C'}
  {e : E ⥤ B} {e' : E' ⥤ B'} {v : E ⥤ C} {v' : E' ⥤ C'} {O : A'} {O₁ : B'} {O₂ : C'} {O₃ : P'}
  {O₄ : E'} {M : A} {N : E}

/-- Isomorphisms that keep arrows from values of functors, in squares beside each other. -/
theorem exists_iso_squareArrow (es : F ⋙ s' = s ⋙ F₁) (er : F₁ ⋙ r' = r ⋙ F₂)
    (eq : F ⋙ q' = q ⋙ F₃) (ea : F₃ ⋙ a' = a ⋙ F₂) (ee : F₄ ⋙ e' = e ⋙ F₁)
    (ev : F₄ ⋙ v' = v ⋙ F₂) (h : s ⋙ r = q ⋙ a) (h' : s' ⋙ r' = q' ⋙ a') (j : e ⋙ r = v)
    (j' : e' ⋙ r' = v') (os : s'.obj O = O₁) (or : r'.obj O₁ = O₂) (oq : q'.obj O = O₃)
    (oa : a'.obj O₃ = O₂) (oe : e'.obj O₄ = O₁) (ov : v'.obj O₄ = O₂) {w : F.obj M ⟶ O}
    {u : F₄.obj N ⟶ O₄} {θ : e.obj N ≅ s.obj M}
    (hθ : F₁.map θ.hom ≫ squareArrow es os w = squareArrow ee oe u) :
    ∃ θ' : v.obj N ≅ a.obj (q.obj M), (∃ h h', θ' = eqToIso h ≪≫ r.mapIso θ ≪≫ eqToIso h') ∧
      F₂.map θ'.hom ≫ squareArrow ea oa (squareArrow eq oq w) = squareArrow ev ov u := by
  have e₂ : F ⋙ q' ⋙ a' = (q ⋙ a) ⋙ F₂ := by
    rw [← Functor.assoc, eq, Functor.assoc, ea, Functor.assoc]
  have o₂ : (q' ⋙ a').obj O = O₂ := (congrArg a'.obj oq).trans oa
  have h₁ := congrArg (squareArrow er or) hθ
  rw [squareArrow_comp, squareArrow_squareArrow es os er or h h' e₂ o₂,
    squareArrow_squareArrow ee oe er or j j' ev ov] at h₁
  have h₂ : squareArrow ea oa (squareArrow eq oq w) = squareArrow e₂ o₂ w := by
    simpa using squareArrow_squareArrow eq oq ea oa rfl rfl e₂ o₂ w
  refine ⟨_, ⟨(Functor.congr_obj j N).symm, Functor.congr_obj h M, rfl⟩, ?_⟩
  rw [h₂]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  exact (congrArg _ h₁).trans (by simp [eqToHom_map])

/-- Arrows to values of a functor with given images, along a section of this functor. -/
theorem map_comp_of_squareArrow {A A' L L' : Type*} [Category* A] [Category* A'] [Category* L]
    [Category* L'] {F : L ⥤ L'} {G : A ⥤ A'} {p : L ⥤ A} {p' : L' ⥤ A'} {a : A ⥤ L} {a' : A' ⥤ L'}
    (ep : F ⋙ p' = p ⋙ G) (ea : G ⋙ a' = a ⋙ F) (h : p ⋙ a = 𝟭 L) (h' : p' ⋙ a' = 𝟭 L') {O : L'}
    {O₁ : A'} (op : p'.obj O = O₁) (oa : a'.obj O₁ = O) {M : A} {N : L} {α : F.obj N ⟶ O}
    {t : M ⟶ p.obj N} {v : G.obj M ⟶ O₁} (ht : G.map t ≫ squareArrow ep op α = v)
    (hN : a.obj (p.obj N) = N) : F.map (a.map t ≫ eqToHom hN) ≫ α = squareArrow ea oa v := by
  have e : F ⋙ 𝟭 L' = 𝟭 L ⋙ F := F.comp_id.trans F.id_comp.symm
  rw [← ht, squareArrow_comp, squareArrow_squareArrow ep op ea oa h h' e rfl,
    squareArrow_id rfl rfl]
  simp

/-- Images of trivial moves. -/
theorem map_map_comp_eqToHom {S : A ⥤ A} {Q : P ⥤ P} (h : s ⋙ r = q ⋙ a) {x : M ⟶ S.obj M}
    (hs : s.obj M = s.obj (S.obj M)) (hx : s.map x = eqToHom hs)
    (h₁ : q.obj (S.obj M) = Q.obj (q.obj M)) (h₂ : a.obj (q.obj M) = a.obj (Q.obj (q.obj M))) :
    a.map (q.map x ≫ eqToHom h₁) = eqToHom h₂ := by
  have h₃ := Functor.congr_hom h.symm x
  simp only [Functor.comp_map, hx, eqToHom_map, eqToHom_trans] at h₃
  simp [h₃, eqToHom_map]

end Functors

section AtPoint

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W' W : Prestack k}
  {ι κ : Type u} (x : point k ⟶ tuplesDeRham X κ)

/-- Local systems at a tuple with coinciding entries. -/
theorem atPoint_restrictToTuple_spreadDiagonal (φ : ι → κ) :
    atPoint (localSystems X W) (x ≫ tuplesDiagonal X φ) ≫ restrictToTuple X W ι =
      (atPoint (localSystems X W) x ≫ restrictToTuple X W κ) ≫ spreadDiagonal X W φ := by
  have h : atPoint (localSystems X W) x ≫ prod.map (𝟙 _) (tuplesDiagonal X φ) =
      atPoint (localSystems X W) (x ≫ tuplesDiagonal X φ) := by
    rw [atPoint, prod.lift_map, Category.comp_id, Category.assoc]
    rfl
  exact (congrArg (· ≫ restrictToTuple X W ι) h).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (map_tuplesDiagonal_restrictToTuple X W φ)).trans
      (Category.assoc _ _ _).symm))

/-- Restriction of local systems to a tuple commutes with maps of targets. -/
theorem atPoint_restrictToTuple_spreadMap (f : W' ⟶ W) :
    (atPoint (localSystems X W') x ≫ restrictToTuple X W' κ) ≫ spreadMap X f κ =
      localSystemsMap X f ≫ atPoint (localSystems X W) x ≫ restrictToTuple X W κ :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (restrictToTuple_spreadMap X f κ)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restrictToTuple X W κ)
      (atPoint_map _ x (localSystemsMap X f))).trans (Category.assoc _ _ _))))

/-- Values of local systems commute with maps of targets. -/
theorem evaluationAt_comp (j : κ) (f : W' ⟶ W) :
    evaluationAt (x ≫ entryPoint X j) W' ≫ f =
      localSystemsMap X f ≫ evaluationAt (x ≫ entryPoint X j) W := by
  have h (B : Prestack k) : evaluationAt (x ≫ entryPoint X j) B =
      (atPoint (localSystems X B) x ≫ restrictToTuple X B κ) ≫ entryValue X B j :=
    (atPoint_restrictToTuple_entryValue B x j).symm.trans (Category.assoc _ _ _).symm
  rw [h, h, Category.assoc, ← spreadMap_entryValue, ← Category.assoc,
    atPoint_restrictToTuple_spreadMap, Category.assoc]

end AtPoint

variable {k : Type u} [Field k] [CharZero k]

/-- Isomorphisms that keep the functions, in squares beside each other. -/
theorem exists_iso_pullFunctions {Z' Z Y' Y L' L P' P B' B : Prestack k} {g : Z' ⟶ Z} {g₁ : Y' ⟶ Y}
    {g₂ : L' ⟶ L} {g₃ : P' ⟶ P} {g₄ : B' ⟶ B} {s : Y ⟶ Z} {s' : Y' ⟶ Z'} {r : L ⟶ Y} {r' : L' ⟶ Y'}
    {q : P ⟶ Z} {q' : P' ⟶ Z'} {a : L ⟶ P} {a' : L' ⟶ P'} {e : Y ⟶ B} {e' : Y' ⟶ B'} {v : L ⟶ B}
    {v' : L' ⟶ B'} (es : s' ≫ g = g₁ ≫ s) (er : r' ≫ g₁ = g₂ ≫ r) (eq : q' ≫ g = g₃ ≫ q)
    (ea : a' ≫ g₃ = g₂ ≫ a) (ee : e' ≫ g₄ = g₁ ≫ e) (ev : v' ≫ g₄ = g₂ ≫ v) (h : r ≫ s = a ≫ q)
    (h' : r' ≫ s' = a' ≫ q') (j : r ≫ e = v) (j' : r' ≫ e' = v') {M : qcohHo.obj (op Z)}
    {N : qcohHo.obj (op B)} {w : (sheafPullback g).obj M ⟶ Tori.unitSheaf Z'}
    {u : (sheafPullback g₄).obj N ⟶ Tori.unitSheaf B'}
    {θ : (sheafPullback e).obj N ≅ (sheafPullback s).obj M}
    (hθ : (sheafPullback g₁).map θ.hom ≫ pullFunctions es w = pullFunctions ee u) :
    ∃ θ' : (sheafPullback v).obj N ≅ (sheafPullback a).obj ((sheafPullback q).obj M),
      (∃ h h', θ' = eqToIso h ≪≫ (sheafPullback r).mapIso θ ≪≫ eqToIso h') ∧
        (sheafPullback g₂).map θ'.hom ≫ pullFunctions ea (pullFunctions eq w) =
          pullFunctions ev u := by
  simp only [pullFunctions_eq] at hθ ⊢
  exact exists_iso_squareArrow (sheafPullback_square es) (sheafPullback_square er)
    (sheafPullback_square eq) (sheafPullback_square ea) (sheafPullback_square ee)
    (sheafPullback_square ev) ((sheafPullback_of_comp h).trans (sheafPullback_of_comp rfl).symm)
    ((sheafPullback_of_comp h').trans (sheafPullback_of_comp rfl).symm) (sheafPullback_of_comp j)
    (sheafPullback_of_comp j') (sheafPullback_unitSheaf _) (sheafPullback_unitSheaf _)
    (sheafPullback_unitSheaf _) (sheafPullback_unitSheaf _) (sheafPullback_unitSheaf _)
    (sheafPullback_unitSheaf _) hθ

/-- The values at a point of an arrow to a sheaf from the base. -/
theorem map_atPoint_comp {L' L D : Prestack k} {g : L' ⟶ L} (x : point k ⟶ D)
    {M : qcohHo.obj (op (prod L D))} {N : qcohHo.obj (op L)}
    {α : (sheafPullback g).obj N ⟶ Tori.unitSheaf L'} {t : M ⟶ (sheafPullback (prod.fst L D)).obj N}
    {v : (sheafPullback (prod.map g (𝟙 D))).obj M ⟶ Tori.unitSheaf (prod L' D)}
    (ht : (sheafPullback (prod.map g (𝟙 D))).map t ≫ pullFunctions (prod.map_fst _ _).symm α = v)
    (h : (sheafPullback (atPoint L x)).obj ((sheafPullback (prod.fst L D)).obj N) = N) :
    (sheafPullback g).map ((sheafPullback (atPoint L x)).map t ≫ eqToHom h) ≫ α =
      pullFunctions (atPoint_map _ x g) v := by
  have e (Y : Prestack k) : sheafPullback (prod.fst Y D) ⋙ sheafPullback (atPoint Y x) = 𝟭 _ :=
    (sheafPullback_of_comp (prod.lift_fst _ _)).trans (sheafPullback_id Y)
  rw [pullFunctions_eq] at ht ⊢
  exact map_comp_of_squareArrow (sheafPullback_square (prod.map_fst _ _).symm)
    (sheafPullback_square (atPoint_map _ x g)) (e _) (e _) (sheafPullback_unitSheaf _)
    (sheafPullback_unitSheaf _) ht h

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u} [CommRing G]
  [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T} {κ : Type u} [Unique κ]
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)
  (φ : ULift.{u} (Fin (m + 1)) → κ) (x : point k ⟶ tuplesDeRham X κ)

include hη hG hW hη' hH hV hW' hT hT' hf ha hc in
/-- **The functions of a degree at a constant tuple** are the functions of a weight, at the value of
the local system at the point. -/
theorem FunctionDegrees.exists_constantTuple {A : qcohHo.obj (op (prod V T))}
    {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'}
    (hw : IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
      ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)) w) :
    ∃ θ : (sheafPullback (evaluationAt (x ≫ entryPoint X default) (prod V T))).obj A ≅
        (sheafPullback (atPoint (localSystems X (prod V T)) (x ≫ tuplesDiagonal X φ))).obj
          (d.atTuples (m + 1)).obj,
      (sheafPullback (localSystemsMap X f)).map θ.hom ≫
        pullFunctions (atPoint_map _ _ (localSystemsMap X f))
          (pullFunctions (restrictToTuple_spreadMap X f _) (d.function m)) =
            pullFunctions (evaluationAt_comp X x default f) w := by
  obtain ⟨θ, hθ⟩ := d.exists_coincide hη hG hW hη' hH hV hW' hT hT' hf ha hc m φ hw
  have h (B : Prestack k) :=
    (Category.assoc _ _ _).trans (atPoint_restrictToTuple_entryValue (X := X) B x default)
  have h' (B : Prestack k) := (atPoint_restrictToTuple_spreadDiagonal (W := B) X x φ).symm
  obtain ⟨θ', -, h₁⟩ := exists_iso_pullFunctions _ (atPoint_restrictToTuple_spreadMap X x f)
    (restrictToTuple_spreadMap X f _) (atPoint_map _ _ (localSystemsMap X f)) _
    (evaluationAt_comp X x default f) (h' _) (h' _) (h _) (h _) hθ
  exact ⟨θ', h₁⟩

include hη hG hW hη' hH hV hT hT' hf ha hc in
/-- **The permutations of a constant tuple** act trivially on the functions of a degree. -/
theorem FunctionDegrees.map_atPoint_move (σ : Equiv.Perm (ULift.{u} (Fin (m + 1)))) (h : _) :
    (sheafPullback (atPoint (localSystems X (prod V T)) (x ≫ tuplesDiagonal X φ))).map
      ((d.atTuples (m + 1)).move σ).hom = eqToHom h :=
  map_map_comp_eqToHom (Q := sheafPullback (prod.map (𝟙 (localSystems X (prod V T)))
    (tuplesDiagonal X σ))) ((sheafPullback_of_comp rfl).trans
    (sheafPullback_of_comp (atPoint_restrictToTuple_spreadDiagonal X x φ)).symm) _
      (d.map_move_eq hη hG hW hη' hH hV hT hT' hf ha hc m φ σ (Functor.congr_obj
        (sheafPullback_of_comp (spreadDiagonal_perm X _ φ σ)) (d.sheaf m).obj).symm)
      (Functor.congr_obj (sheafPullback_square
        (map_tuplesDiagonal_restrictToTuple X _ σ).symm) (d.sheaf m).obj) h

end MainEquivalence
