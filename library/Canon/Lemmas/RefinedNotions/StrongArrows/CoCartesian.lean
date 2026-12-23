import Canon.Lemmas.InfinityCat.CoCartesianOfComposite
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.RefinedNotions.StrongArrows.Marked

/-!
# The strong arrows are a coCartesian fibration

If the rows are coCartesian fibrations over the pointed finite sets, then so are the strong arrows,
and an edge of the strong arrows is coCartesian exactly if its values at the vertices are.

## Main results

* `RefinedNotions.isCoCartesianFibration_strongProj`
* `RefinedNotions.isCoCartesianEdge_strongProj_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat Limits
open CartesianMonoidalCategory (fst snd lift)
open ComparisonTheorems.TCPresentation.StrongArrows

namespace RefinedNotions

/-- Restriction to the vertices, relative to an inner fibration. -/
theorem exists_innerFibration_vertices {X S : SSet.{u}} (K : SSet.{u}) (p : X ⟶ S)
    [InnerFibration p] :
    ∃ (P : SSet.{u}) (a : P ⟶ (ihom (vertexPart K : SSet.{u})).obj X) (b : P ⟶ (ihom K).obj S)
      (q : (ihom K).obj X ⟶ P),
      IsPullback a b ((ihom _).map p) ((MonoidalClosed.pre (vertexPart K).ι).app S) ∧
        q ≫ a = (MonoidalClosed.pre (vertexPart K).ι).app X ∧ q ≫ b = (ihom K).map p ∧
          InnerFibration q :=
  let sq := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (vertexPart K).ι p
  ⟨sq.pt, sq.fst, sq.snd, sq.π, sq.isPullback, sq.π_fst, sq.π_snd,
    innerFibration_pullbackObjObjπ sq⟩

/-- A family of maps out of `K` with coCartesian values is coCartesian relative to its values at the
vertices. -/
theorem isCoCartesianEdge_vertices {K X S P : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : InnerFibration p) {a : P ⟶ (ihom (vertexPart K : SSet.{u})).obj X}
    {b : P ⟶ (ihom K).obj S} {q : (ihom K).obj X ⟶ P}
    (sq : IsPullback a b ((ihom _).map p) ((MonoidalClosed.pre (vertexPart K).ι).app S))
    (ha : q ≫ a = (MonoidalClosed.pre (vertexPart K).ι).app X) (hb : q ≫ b = (ihom K).map p)
    (hq : InnerFibration q) {e : ((ihom K).obj X) _⦋1⦌}
    (he : ∀ v : K _⦋0⦌, IsCoCartesianEdge p ((evalVertex X v).app _ e)) :
    IsCoCartesianEdge q e := by
  have hbi : InnerFibration b := ⟨MorphismProperty.of_isPullback sq InnerFibration.mem⟩
  have : Quasicategory P := quasicategory_of_innerFibration b
  have hv {L : SSet.{u}} (v : L _⦋0⦌) (x : ((ihom L).obj X) _⦋1⦌) :
      (evalVertex X v).app _ x = ((ihom.ev L).app X).app _ (L.σ 0 v, x) :=
    congrArg (fun z => ((ihom.ev L).app X).app _ (z, x)) (const_app_one v x)
  refine IsCoCartesianEdge.of_comp (q := b) hq ?_ (IsCoCartesianEdge.of_isPullback sq ?_)
  · rw [hb]
    exact isCoCartesianEdge_ihom_map hp _ fun v => hv v e ▸ he v
  · refine isCoCartesianEdge_ihom_map hp _ fun v => ?_
    rw [← hv]
    have h : (q ≫ a) ≫ evalVertex X v = evalVertex X v.1 := by
      rw [ha]
      exact pre_vertexPart_evalVertex v.1
    exact congrArg (fun φ => φ.app _ e) h ▸ he v.1

/-- CoCartesian edges extend stably from their source. -/
theorem isStablyExtendable_source {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (w : Δ[1] ⟶ S) :
    IsStablyExtendable p (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) Set.univ
      w := by
  intro T T'
  refine HasMarkedExtensions.of_inverse (lift (snd _ _) (fst _ _)) (lift (snd _ _) (fst _ _))
    ?_ ?_ ?_ ?_ ?_ (exists_transport_from_vertex_zero hp 1 T' ∅ (snd _ _ ≫ w))
  · ext <;> rfl
  · ext <;> rfl
  · ext Δ ⟨x, t⟩
    exact (Subcomplex.mem_unionProd_iff _ _ (x, t)).trans (or_comm.trans
      (Subcomplex.mem_unionProd_iff _ _ (t, x)).symm)
  · intro e
    exact or_comm
  · rfl

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K : SSet.{u}} {l : Fin m → SimplexCategory}
  (hπ : ∀ l, IsCoCartesianFibration (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (v₀ : K _⦋0⦌)

include hπ

/-- The strong arrows are an inner fibration over the pointed finite sets. -/
theorem innerFibration_strongProj : InnerFibration (strongProj π K l v₀) := by
  have := (hπ (op l)).1
  have h₀ := (hπ (op (zeroIndex m))).1
  obtain ⟨P, a, b, q, sq, ha, hb, hq⟩ := exists_innerFibration_vertices K
    (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
  refine (innerFibration_iff _).2 fun A B i hi => ⟨fun {f w} s => ?_⟩
  have hlift {X Y : SSet.{u}} (r : X ⟶ Y) [InnerFibration r] (x : A ⟶ X) (y : B ⟶ Y)
      (h : x ≫ r = i ≫ y) : ∃ z, i ≫ z = x ∧ z ≫ r = y := by
    have : HasLiftingProperty i r := (innerFibration_iff _).1 inferInstance _ hi
    exact ⟨(CommSq.mk h).lift, (CommSq.mk h).fac_left, (CommSq.mk h).fac_right⟩
  choose e he₁ he₂ using fun v => hlift (π.app (op (zeroIndex m)) : _ ⟶ NFin.{u})
    (f ≫ strongEval π K l v) w (by
      rw [Category.assoc, strongEval_over v₀]
      exact s.w)
  obtain ⟨F, hF, hFw, -⟩ := exists_strongHom_of_lift i f w s.w e he₁ he₂ sq ha hb
    fun t ht => hlift q _ _ ht
  exact ⟨⟨⟨F, hF, hFw⟩⟩⟩

include hdeg

/-- Strong arrows with coCartesian values at the vertices are coCartesian. -/
theorem isCoCartesianEdge_strongProj {e : (strongArrows π K l : SSet.{u}) _⦋1⦌}
    (he : ∀ v, IsCoCartesianEdge (π.app (op (zeroIndex m))) ((strongEval π K l v).app _ e)) :
    IsCoCartesianEdge (strongProj π K l v₀) e := by
  have := (hπ (op l)).1
  obtain ⟨P, a, b, q, sq, ha, hb, hq⟩ := exists_innerFibration_vertices K
    (π.app (op l) : 𝒱.obj (op l) ⟶ NFin.{u})
  have hq' : IsCoCartesianEdge q e.1 := isCoCartesianEdge_vertices (S := NFin.{u}) this sq ha hb hq
    fun v => by
    have h := congrArg (fun φ => φ.app _ e) (strongEval_comp_map π K l v)
    exact h ▸ hdeg l _ (he v)
  intro n f w hf hfe
  choose r hr₁ hr₂ using fun v => he v n (f ≫ strongEval π K l v) w
    (by rw [Category.assoc, strongEval_over v₀, hf]) (congrArg ((strongEval π K l v).app _) hfe)
  obtain ⟨F, hF, hFw, -⟩ := exists_strongHom_of_lift _ f w hf r hr₁ hr₂ sq ha hb
    fun t ht => hq' n _ t ht (congrArg Subtype.val hfe)
  exact ⟨F, hF, hFw⟩

/-- Edges of the base lift to strong arrows with coCartesian values at the vertices. -/
theorem exists_edge_strongArrows (x : (strongArrows π K l : SSet.{u}) _⦋0⦌) (f : NFin.{u} _⦋1⦌)
    (hf : NFin.{u}.δ 1 f = (strongProj π K l v₀).app _ x) :
    ∃ e : (strongArrows π K l : SSet.{u}) _⦋1⦌, (strongArrows π K l : SSet.{u}).δ 1 e = x ∧
      (strongProj π K l v₀).app _ e = f ∧
        ∀ v, IsCoCartesianEdge (π.app (op (zeroIndex m))) ((strongEval π K l v).app _ e) := by
  let A : (Δ[1] : SSet.{u}).Subcomplex :=
    Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  let w : Δ[1] ⟶ NFin.{u} := SSet.yonedaEquiv.symm f
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hz : w.app _ z = (strongProj π K l v₀).app _ x := by
    rw [← hf]
    have h : z = (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objEquiv.symm (𝟙 _)) :=
      stdSimplex.obj₀Equiv.injective rfl
    rw [h, δ_naturality_apply]
    exact congrArg (NFin.{u}.δ 1) (SSet.yonedaEquiv.apply_symm_apply f)
  have hc {Δ : SimplexCategoryᵒᵖ} {b : (Δ[1] : SSet.{u}).obj Δ} {t : (Δ[0] : SSet.{u}).obj Δ}
      (h : (b, t) ∈ (A.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).obj Δ) :
      b = (SSet.const z : (Δ[1] : SSet.{u}) ⟶ _).app _ b := by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h | h
    · exact h.elim
    · obtain ⟨g, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
      exact congrArg (fun g => (Δ[1] : SSet.{u}).map g z) (Subsingleton.elim _ _)
  obtain ⟨F, hF, hFw, hFM⟩ := exists_strongHom_extension (A := A) (M := Set.univ) (w := w)
    (T := Δ[0]) (T' := ⊥) (v₀ := v₀) hdeg
    (isStablyExtendable_source (S := NFin.{u}) (hπ _) _)
    (isStablyExtendable_source (S := NFin.{u}) (hπ _) _) (SSet.const x) (by
      rw [const_comp, ← hz, ← const_comp]
      ext Δ ⟨⟨b, t⟩, hb⟩
      exact congrArg (w.app Δ) (hc hb).symm)
    (fun y _ v => by
      rw [const_comp, const_app_one]
      exact isCoCartesianEdge_σ (S := NFin.{u}) (hπ (op (zeroIndex m))).1 _)
  let y : (Δ[1] ⊗ Δ[0] : SSet.{u}) _⦋1⦌ :=
    (stdSimplex.objEquiv.symm (𝟙 _), (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
  refine ⟨F.app _ y, ?_, ?_, fun v => hFM y (Or.inl ⟨Set.mem_univ _, _, rfl⟩) v⟩
  · rw [← δ_naturality_apply]
    have hy : (Δ[1] ⊗ Δ[0] : SSet.{u}).δ 1 y = (z, (Δ[0] : SSet.{u}).δ 1 y.2) :=
      Prod.ext (stdSimplex.obj₀Equiv.injective rfl) rfl
    have hz' : (z, (Δ[0] : SSet.{u}).δ 1 y.2) ∈
        (A.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Subcomplex.mem_ofSimplex_obj z))
    rw [hy]
    refine (congrArg (fun φ => φ.app _ ⟨_, hz'⟩) hF).trans ?_
    exact (congrArg (fun g => (strongArrows π K l : SSet.{u}).map g x)
      (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)
  · exact (congrArg (fun φ => φ.app _ y) hFw).trans (SSet.yonedaEquiv.apply_symm_apply f)

/-- The strong arrows are a coCartesian fibration over the pointed finite sets. -/
theorem isCoCartesianFibration_strongProj : IsCoCartesianFibration (strongProj π K l v₀) := by
  refine ⟨innerFibration_strongProj hπ v₀, fun x f hf => ?_⟩
  obtain ⟨e, he, hef, hev⟩ := exists_edge_strongArrows hπ hdeg v₀ x f hf
  exact ⟨e, he, hef, isCoCartesianEdge_strongProj hπ hdeg v₀ hev⟩

/-- Strong arrows are coCartesian exactly if their values at the vertices are. -/
theorem isCoCartesianEdge_strongProj_iff {e : (strongArrows π K l : SSet.{u}) _⦋1⦌} :
    IsCoCartesianEdge (strongProj π K l v₀) e ↔
      ∀ v, IsCoCartesianEdge (π.app (op (zeroIndex m))) ((strongEval π K l v).app _ e) := by
  refine ⟨fun he v => ?_, isCoCartesianEdge_strongProj hπ hdeg v₀⟩
  obtain ⟨w, hw, hwe, hwv⟩ := exists_edge_strongArrows hπ hdeg v₀ _ _
    (δ_naturality_apply (strongProj π K l v₀) (1 : Fin 2) e).symm
  exact IsCoCartesianEdge.app_of_same_source (S := NFin.{u}) (T := NFin.{u})
    (innerFibration_strongProj hπ v₀) (hπ _).1 (strongEval π K l v) he
    (isCoCartesianEdge_strongProj hπ hdeg v₀ hwv) hw.symm hwe (hwv v)

end RefinedNotions
