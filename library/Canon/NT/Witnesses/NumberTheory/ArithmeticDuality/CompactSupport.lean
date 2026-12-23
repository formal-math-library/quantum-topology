import Canon.NumberTheory.ArithmeticDuality.CompactSupport

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace NT.Witnesses.NumberTheory.ArithmeticDuality.CompactSupport

section Point

variable (m : ℕ)

abbrev pointTopology : GrothendieckTopology (Discrete PUnit.{1}) := ⊥

def constZMod : Sheaf pointTopology (ModuleCat.{0} (ZMod m)) :=
  ⟨(Functor.const _).obj (ModuleCat.of (ZMod m) (ZMod m)), Presheaf.isSheaf_bot _⟩

def degreeSubgroup (s : ℤ) (F : Sheaf pointTopology (ModuleCat.{0} (ZMod m))) :
    AddSubgroup (constZMod m ⟶ F) where
  carrier := {y | s = 3 ∨ y = 0}
  add_mem' := by
    rintro a b (h | rfl) (h' | rfl)
    exacts [Or.inl h, Or.inl h, Or.inl h', Or.inr (add_zero _)]
  zero_mem' := Or.inr rfl
  neg_mem' := by
    rintro a (h | rfl)
    exacts [Or.inl h, Or.inr neg_zero]

def hc (s : ℤ) : Sheaf pointTopology (ModuleCat.{0} (ZMod m)) ⥤ AddCommGrpCat.{0} where
  obj F := AddCommGrpCat.of (degreeSubgroup m s F)
  map f := AddCommGrpCat.ofHom
    { toFun := fun y => ⟨y.1 ≫ f, y.2.imp id (fun h => by rw [h, zero_comp])⟩
      map_zero' := Subtype.ext zero_comp
      map_add' := fun _ _ => Subtype.ext (Preadditive.add_comp _ _ _ _ _ _) }
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

def smulEnd (a : ZMod m) : constZMod m ⟶ constZMod m :=
  ObjectProperty.homMk
    { app := fun _ => ModuleCat.ofHom (a • LinearMap.id)
      naturality := fun _ _ _ => by ext; simp [constZMod] }

def endEquiv : (constZMod m ⟶ constZMod m) ≃+ ZMod m where
  toFun φ := (φ.hom.app (op ⟨⟨⟩⟩)).hom (1 : ZMod m)
  invFun a := smulEnd m a
  left_inv φ := by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun X => ?_))
    obtain ⟨⟨⟨⟩⟩⟩ := X
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact mul_one (M := ZMod m) _
  right_inv a := by
    exact mul_one a
  map_add' _ _ := rfl

def traceIso :
    (hc m (2 * ((0 : ℕ) : ℤ) + 3)).obj (constZMod m) ≅ AddCommGrpCat.of (ULift.{0} (ZMod m)) :=
  AddEquiv.toAddCommGrpIso
    { toFun := fun y => ULift.up (endEquiv m y.1)
      invFun := fun a => ⟨smulEnd m a.down, Or.inl (by norm_num)⟩
      left_inv := fun y => Subtype.ext ((endEquiv m).symm_apply_apply y.1)
      right_inv := fun a => congrArg ULift.up ((endEquiv m).apply_symm_apply a.down)
      map_add' := fun a b => congrArg ULift.up (map_add (endEquiv m) a.1 b.1) }

attribute [local instance] HasExt.standard

def action (F : Sheaf pointTopology (ModuleCat.{0} (ZMod m))) :
    (r : ℕ) → (s : ℤ) → s + r = 2 * ((0 : ℕ) : ℤ) + 3 →
      Sheaf.ExtMod F (constZMod m) r →+ (hc m s).obj F →+
        (hc m (2 * ((0 : ℕ) : ℤ) + 3)).obj (constZMod m)
  | 0, _, _ => AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => ⟨y.1 ≫ Ext.addEquiv₀ x, Or.inl (by norm_num)⟩)
      (fun _ _ => Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)))
      (fun a b => AddMonoidHom.ext fun y => Subtype.ext
        (show y.1 ≫ Ext.addEquiv₀ (a + b) = y.1 ≫ Ext.addEquiv₀ a + y.1 ≫ Ext.addEquiv₀ b by
          rw [map_add, Preadditive.comp_add]))
  | _ + 1, _, _ => 0

theorem addEquiv₀_mk₀_comp {F F' G : Sheaf pointTopology (ModuleCat.{0} (ZMod m))}
    (f : F' ⟶ F) (x : Ext F G 0) :
    Ext.addEquiv₀ ((Ext.mk₀ f).comp x (zero_add 0)) = f ≫ Ext.addEquiv₀ x := by
  rw [← Ext.mk₀_addEquiv₀_apply x, Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
  exact Ext.addEquiv₀.apply_symm_apply _

end Point

end NT.Witnesses.NumberTheory.ArithmeticDuality.CompactSupport
