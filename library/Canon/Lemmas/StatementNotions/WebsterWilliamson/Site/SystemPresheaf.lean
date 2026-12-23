import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeCharts

/-!
# The presheaf on the charts of a projective system

A projective system of sheaves on the lisse-étale site with a Frobenius isomorphism gives a presheaf
on the charts: its sections are the compatible families of sections on all conjugates of the scheme
of a chart.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack

namespace QuotientStack.Chart

variable {p q r : Chart S F} {l m n m' n' : ℤ}

theorem conj_map_schemeMap_succ (f : p ⟶ q) (h : m + 1 = n) (h' : m' + 1 = n')
    (hm : f.power + m = m') (hn : f.power + n = n') :
    (LisseEtale.conj (frobenius k F).symm).map (schemeMap f hm) ≫ succ q h =
      succ p h' ≫ schemeMap f hn := by
  have h₁ : f.algHom.comp (AlgHom.id k q.ring) = (AlgHom.id k p.ring).comp f.algHom := rfl
  have h₂ : mapGroup f.algHom 1 * f.translation =
      mapGroup (AlgHom.id k p.ring) f.translation * 1 := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  exact LisseEtale.Hom.ext h₁ h₂

theorem isIso_succ (p : Chart S F) (h : m + 1 = n) : IsIso (succ p h) := by
  have e₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have e₂ : mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have e₃ : (1 : S.Group p.ring) • p.point = mapPoint (AlgHom.id k p.ring) p.point :=
    (one_smul _ _).trans (mapPoint_id _).symm
  let g : p.scheme n ⟶ (LisseEtale.conj (frobenius k F).symm).obj (p.scheme m) :=
    .mk (p := p.scheme n) (q := (LisseEtale.conj (frobenius k F).symm).obj (p.scheme m))
      (AlgHom.id k p.ring)
      (succ p h).comp_structureMap.symm 1 e₃
  exact ⟨g, LisseEtale.Hom.ext e₁ e₂, LisseEtale.Hom.ext e₁ e₂⟩

end QuotientStack.Chart

namespace WeilSystem

open QuotientStack.Chart

variable {R : Type} [CommRing R] (V : Endofunctor.Algebra (frobeniusPullback S F R))
  {p q r : Chart S F} {l m n m' n' : ℤ}

/-- The Frobenius map between the sections on two conjugates of a chart. -/
def shift (p : Chart S F) (i : ℕ) (h : m + 1 = n) :
    (V.a.obj (op i)).obj.obj (op (p.scheme n)) ⟶ (V.a.obj (op i)).obj.obj (op (p.scheme m)) :=
  (V.a.obj (op i)).obj.map (succ p h).op ≫ (V.str.app (op i)).hom.app (op (p.scheme m))

/-- The inverse image of sections under a map of charts. -/
def pull (f : p ⟶ q) (h : f.power + n = m) :
    (V.a.obj (op q.level)).obj.obj (op (q.scheme n)) ⟶
      (V.a.obj (op p.level)).obj.obj (op (p.scheme m)) :=
  (V.a.obj (op q.level)).obj.map (schemeMap f h).op ≫
    (V.a.map (homOfLE f.level_le).op).hom.app (op (p.scheme m))

theorem shift_pull (f : p ⟶ q) (h : m + 1 = n) (h' : m' + 1 = n')
    (hm : f.power + m = m') (hn : f.power + n = n') :
    shift V q q.level h ≫ pull V f hm = pull V f hn ≫ shift V p p.level h' := by
  ext s
  have e₁ := (V.a.obj (op q.level)).obj.map_comp (succ q h).op
    ((LisseEtale.conj (frobenius k F).symm).map (schemeMap f hm)).op
  have e₂ := (V.a.obj (op q.level)).obj.map_comp (schemeMap f hn).op (succ p h').op
  have e₃ := congrArg (fun g ↦ (V.a.obj (op q.level)).obj.map g.op)
    (conj_map_schemeMap_succ f h h' hm hn)
  have e₄ := (V.str.app (op q.level)).hom.naturality (schemeMap f hm).op
  have e₅ := (V.a.map (homOfLE f.level_le).op).hom.naturality (succ p h').op
  have e₆ := congr(($(V.str.naturality (homOfLE f.level_le).op)).hom.app (op (p.scheme m')))
  refine (congrArg ((V.a.map (homOfLE f.level_le).op).hom.app (op (p.scheme m')))
    ((congr($e₄ ((V.a.obj (op q.level)).obj.map (succ q h).op s))).symm.trans
      (congrArg ((V.str.app (op q.level)).hom.app (op (p.scheme m')))
        congr($(e₁.symm.trans (e₃.trans e₂)) s)))).trans ?_
  refine (congr($e₆ ((V.a.obj (op q.level)).obj.map (succ p h').op
    ((V.a.obj (op q.level)).obj.map (schemeMap f hn).op s)))).symm.trans ?_
  exact congrArg ((V.str.app (op p.level)).hom.app (op (p.scheme m')))
    congr($e₅ ((V.a.obj (op q.level)).obj.map (schemeMap f hn).op s))

theorem pull_id (h : (𝟙 p : p ⟶ p).power + n = n) : pull V (𝟙 p) h = 𝟙 _ := by
  ext s
  have e₁ := congrArg (fun g ↦ (V.a.obj (op p.level)).obj.map g.op) (schemeMap_id h)
  have e₂ := (V.a.obj (op p.level)).obj.map_id (op (p.scheme n))
  have e₃ := congr(($(V.a.map_id (op p.level))).hom.app (op (p.scheme n)))
  exact (congr($e₃ ((V.a.obj (op p.level)).obj.map (schemeMap (𝟙 p) h).op s))).trans
    congr($(e₁.trans e₂) s)

theorem pull_comp {f : p ⟶ q} {g : q ⟶ r} (h : f.power + m = l) (h' : g.power + n = m)
    (h'' : (f ≫ g).power + n = l) : pull V (f ≫ g) h'' = pull V g h' ≫ pull V f h := by
  ext s
  have e₁ := congrArg (fun g ↦ (V.a.obj (op r.level)).obj.map g.op) (schemeMap_comp h h' h'')
  have e₂ := (V.a.obj (op r.level)).obj.map_comp (schemeMap g h').op (schemeMap f h).op
  have e₃ := congr(($(V.a.map_comp (homOfLE g.level_le).op (homOfLE f.level_le).op)).hom.app
    (op (p.scheme l)))
  have e₄ := (V.a.map (homOfLE g.level_le).op).hom.naturality (schemeMap f h).op
  refine (congr($e₃ ((V.a.obj (op r.level)).obj.map (schemeMap (f ≫ g) h'').op s))).trans ?_
  refine congrArg ((V.a.map (homOfLE f.level_le).op).hom.app (op (p.scheme l))) ?_
  refine (congrArg ((V.a.map (homOfLE g.level_le).op).hom.app (op (p.scheme l)))
    congr($(e₁.trans e₂) s)).trans ?_
  exact congr($e₄ ((V.a.obj (op r.level)).obj.map (schemeMap g h').op s))

/-- The families of sections on the conjugates of a chart that correspond to each other under the
Frobenius maps. -/
def families (p : Chart S F) :
    Submodule R (∀ n : ℤ, (V.a.obj (op p.level)).obj.obj (op (p.scheme n))) where
  carrier := {s | ∀ {m n : ℤ} (h : m + 1 = n), shift V p p.level h (s n) = s m}
  add_mem' {s t} hs ht {m n} h := by rw [Pi.add_apply, map_add, hs h, ht h, Pi.add_apply]
  zero_mem' {m n} h := map_zero _
  smul_mem' c s hs {m n} h := by rw [Pi.smul_apply, map_smul, hs h, Pi.smul_apply]

variable {V} in
/-- The inverse image of a family under a map of charts. -/
def families.map (f : p ⟶ q) : families V q →ₗ[R] families V p where
  toFun s := ⟨fun m ↦ pull V f (add_sub_cancel f.power m) (s.1 (m - f.power)), fun {m n} h ↦ by
    have h' : m - f.power + 1 = n - f.power := by rw [← h]; ring
    exact (congr($(shift_pull V f h' h (add_sub_cancel _ _) (add_sub_cancel _ _))
      (s.1 (n - f.power)))).symm.trans (congrArg (pull V f (add_sub_cancel f.power m)) (s.2 h'))⟩
  map_add' s t := Subtype.ext (funext fun m ↦ map_add _ _ _)
  map_smul' c s := Subtype.ext (funext fun m ↦ map_smul _ _ _)

theorem families.map_apply (f : p ⟶ q) (h : f.power + n = m) (s : families V q) :
    (map f s).1 m = pull V f h (s.1 n) := by
  obtain rfl : n = m - f.power := by rw [← h]; ring
  rfl

/-- The presheaf on the charts that belongs to a projective system with a Frobenius map. -/
def toPresheaf : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj p := .of R (families V p.unop)
  map f := ModuleCat.ofHom (families.map f.unop)
  map_id p := by
    ext s m
    exact (families.map_apply V (𝟙 p.unop) (zero_add m) s).trans
      congr($(pull_id V (p := p.unop) (zero_add m)) (s.1 m))
  map_comp {p q r} f g := by
    ext s m
    have h₁ : g.unop.power + (m - g.unop.power) = m := add_sub_cancel _ _
    have h₂ : f.unop.power + (m - g.unop.power - f.unop.power) = m - g.unop.power :=
      add_sub_cancel _ _
    have h₃ : (g.unop ≫ f.unop).power + (m - g.unop.power - f.unop.power) = m := by
      rw [Chart.power_comp, add_assoc, h₂, h₁]
    exact (families.map_apply V (g.unop ≫ f.unop) h₃ s).trans
      congr($(pull_comp V h₁ h₂ h₃) (s.1 (m - g.unop.power - f.unop.power)))

end WeilSystem

end WebsterWilliamson
